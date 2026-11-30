import OMAStatements.S_mo_465870
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.OrderedExponentialCounterexample

open MeasureTheory

noncomputable section

def x (s : ℝ) : ℝ := Real.sin s

def y (s : ℝ) : ℝ := 1 - Real.cos s

def u (s : ℝ) : ℝ := Real.sqrt (3 - 2 * Real.cos s)

def a (s : ℝ) : ℝ := Real.cos s / (2 * u s)

def b (s : ℝ) : ℝ := Real.sin s / (2 * u s)

def q (s : ℝ) : ℝ := u s + x s

def ρ (s : ℝ) : ℝ := Real.sqrt (q s)

def ω (s : ℝ) : ℝ := b s / q s

def θ (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, ω t

def base (s : ℝ) : Fin 2 → ℝ := ![Real.cos (θ s), Real.sin (θ s)]

def perp (s : ℝ) : Fin 2 → ℝ := ![-Real.sin (θ s), Real.cos (θ s)]

def X (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = 0 then ρ s * base s j else (y s / ρ s) * base s j + (1 / ρ s) * perp s j

theorem radicand_pos (s : ℝ) : 0 < 3 - 2 * Real.cos s := by
  linarith [Real.cos_le_one s]

theorem u_pos (s : ℝ) : 0 < u s := Real.sqrt_pos.2 (radicand_pos s)

theorem u_sq (s : ℝ) : u s ^ 2 = 1 + x s ^ 2 + y s ^ 2 := by
  unfold u x y
  rw [Real.sq_sqrt (radicand_pos s).le]
  nlinarith only [Real.sin_sq_add_cos_sq s]

theorem u_le_three (s : ℝ) : u s ≤ 3 := by
  have hsq : u s ^ 2 = 3 - 2 * Real.cos s := Real.sq_sqrt (radicand_pos s).le
  by_contra! h
  have hmul : 3 * 3 ≤ u s * u s := mul_le_mul h.le h.le (by norm_num) (u_pos s).le
  nlinarith only [hsq, hmul, Real.neg_one_le_cos s]

theorem q_pos (s : ℝ) : 0 < q s := by
  unfold q
  by_contra! h
  have hv : 0 ≤ u s - x s := by linarith [u_pos s]
  have hmul := mul_nonpos_of_nonneg_of_nonpos hv h
  nlinarith only [u_sq s, hmul, sq_nonneg (y s)]

theorem ρ_pos (s : ℝ) : 0 < ρ s := Real.sqrt_pos.2 (q_pos s)

theorem ρ_sq (s : ℝ) : ρ s ^ 2 = q s := Real.sq_sqrt (q_pos s).le

theorem continuous_u : Continuous u :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos))

theorem continuous_a : Continuous a :=
  Real.continuous_cos.div (continuous_const.mul continuous_u) fun s => by
    exact mul_ne_zero (by norm_num) (u_pos s).ne'

theorem continuous_b : Continuous b :=
  Real.continuous_sin.div (continuous_const.mul continuous_u) fun s => by
    exact mul_ne_zero (by norm_num) (u_pos s).ne'

theorem continuous_q : Continuous q := continuous_u.add Real.continuous_sin

theorem continuous_ω : Continuous ω := continuous_b.div continuous_q fun s => (q_pos s).ne'

theorem derivative_u (s : ℝ) : HasDerivAt u (Real.sin s / u s) s := by
  have hr : HasDerivAt (fun t : ℝ => 3 - 2 * Real.cos t) (0 - 2 * -Real.sin s) s := by
    simpa using! (hasDerivAt_const s (3 : ℝ)).sub ((Real.hasDerivAt_cos s).const_mul 2)
  have heq : Real.sin s / u s = (0 - 2 * -Real.sin s) / (2 * u s) := by
    field_simp [(u_pos s).ne']
    ring
  rw [heq]
  simpa only [u] using! hr.sqrt (radicand_pos s).ne'

theorem derivative_y (s : ℝ) : HasDerivAt y (2 * b s * u s) s := by
  have heq : 2 * b s * u s = 0 - -Real.sin s := by
    unfold b
    field_simp [(u_pos s).ne']
    ring
  rw [heq]
  simpa [y] using! (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)

theorem derivative_ρ (s : ℝ) : HasDerivAt ρ (a s * ρ s + b s * y s / ρ s) s := by
  have hq : HasDerivAt q (Real.sin s / u s + Real.cos s) s := by
    simpa [q, x] using! (derivative_u s).add (Real.hasDerivAt_sin s)
  have heq : a s * ρ s + b s * y s / ρ s =
      (Real.sin s / u s + Real.cos s) / (2 * ρ s) := by
    have hc : ρ s ^ 2 = u s + Real.sin s := ρ_sq s
    have hmul := congrArg (fun t : ℝ => Real.cos s * t) hc
    unfold a b y
    field_simp [(u_pos s).ne', (ρ_pos s).ne']
    nlinarith only [hmul]
  rw [heq]
  simpa only [ρ] using! hq.sqrt (q_pos s).ne'

theorem derivative_θ (s : ℝ) : HasDerivAt θ (ω s) s :=
  intervalIntegral.integral_hasDerivAt_right (continuous_ω.intervalIntegrable _ _)
    continuous_ω.stronglyMeasurable.stronglyMeasurableAtFilter continuous_ω.continuousAt

theorem derivative_base (s : ℝ) (j : Fin 2) :
    HasDerivAt (fun t => base t j) (ω s * perp s j) s := by
  fin_cases j
  · simpa [base, perp, mul_comm, Function.comp_def] using!
      (Real.hasDerivAt_cos (θ s)).comp s (derivative_θ s)
  · simpa [base, perp, mul_comm, Function.comp_def] using!
      (Real.hasDerivAt_sin (θ s)).comp s (derivative_θ s)

theorem derivative_perp (s : ℝ) (j : Fin 2) :
    HasDerivAt (fun t => perp t j) (-ω s * base s j) s := by
  fin_cases j
  · simpa [base, perp, mul_comm, Function.comp_def] using!
      ((Real.hasDerivAt_sin (θ s)).comp s (derivative_θ s)).neg
  · simpa [base, perp, mul_comm, Function.comp_def] using!
      (Real.hasDerivAt_cos (θ s)).comp s (derivative_θ s)

theorem X_zero : X 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, base, perp, θ, ρ, q, u, x, y, Matrix.one_apply]

end

end OMA.OrderedExponentialCounterexample

namespace OMA.OrderedExponentialCounterexample

open scoped Matrix.Norms.Elementwise

noncomputable section

def coefficient (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a s, b s; b s, -a s]

private def ratio (s : ℝ) : ℝ := y s / ρ s

private def invRadius (s : ℝ) : ℝ := 1 / ρ s

private theorem ω_mul_ρ (s : ℝ) : ρ s * ω s = b s * invRadius s := by
  unfold ω invRadius
  rw [← ρ_sq s]
  field_simp [(ρ_pos s).ne']

private theorem derivative_invRadius (s : ℝ) :
    HasDerivAt invRadius (-a s * invRadius s - ω s * ratio s) s := by
  have heq : -a s * invRadius s - ω s * ratio s =
      (0 * ρ s - 1 * (a s * ρ s + b s * y s / ρ s)) / ρ s ^ 2 := by
    unfold invRadius ratio ω
    rw [← ρ_sq s]
    field_simp [(ρ_pos s).ne']
    ring
  rw [heq]
  simpa only [invRadius] using!
    (hasDerivAt_const s (1 : ℝ)).fun_div (derivative_ρ s) (ρ_pos s).ne'

private theorem derivative_ratio (s : ℝ) :
    HasDerivAt ratio (b s * ρ s - a s * ratio s + ω s * invRadius s) s := by
  have heq : b s * ρ s - a s * ratio s + ω s * invRadius s =
      (2 * b s * u s * ρ s - y s * (a s * ρ s + b s * y s / ρ s)) / ρ s ^ 2 := by
    have hidentity : 2 * u s * q s - y s ^ 2 = q s ^ 2 + 1 := by
      unfold q
      nlinarith only [u_sq s]
    have hweighted := congrArg (fun z : ℝ => b s * z) hidentity
    rw [← ρ_sq s] at hweighted
    unfold ratio ω invRadius
    rw [← ρ_sq s]
    field_simp [(ρ_pos s).ne']
    nlinarith only [hweighted]
  rw [heq]
  simpa only [ratio] using! (derivative_y s).fun_div (derivative_ρ s) (ρ_pos s).ne'

theorem derivative_X (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => X t i j) ((coefficient s * X s) i j) s := by
  fin_cases i
  · change HasDerivAt (fun t => X t (0 : Fin 2) j) ((coefficient s * X s) 0 j) s
    have h := (derivative_ρ s).fun_mul (derivative_base s j)
    have heq : (coefficient s * X s) (0 : Fin 2) j =
        (a s * ρ s + b s * y s / ρ s) * base s j + ρ s * (ω s * perp s j) := by
      simp [coefficient, X, Matrix.mul_apply, Fin.sum_univ_two]
      have hω : ρ s * (ω s * perp s j) = b s * ((ρ s)⁻¹ * perp s j) := by
        simpa only [invRadius, one_div, mul_assoc] using
          congrArg (fun z : ℝ => z * perp s j) (ω_mul_ρ s)
      rw [hω]
      simp only [div_eq_mul_inv]
      ring
    rw [heq]
    simpa [X] using! h
  · change HasDerivAt (fun t => X t (1 : Fin 2) j) ((coefficient s * X s) 1 j) s
    have h := ((derivative_ratio s).fun_mul (derivative_base s j)).fun_add
      ((derivative_invRadius s).fun_mul (derivative_perp s j))
    have heq : (coefficient s * X s) (1 : Fin 2) j =
        (b s * ρ s - a s * ratio s + ω s * invRadius s) * base s j +
          ratio s * (ω s * perp s j) +
        ((-a s * invRadius s - ω s * ratio s) * perp s j +
          invRadius s * (-ω s * base s j)) := by
      simp [coefficient, X, Matrix.mul_apply, Fin.sum_univ_two, ratio, invRadius]
      ring
    rw [heq]
    simpa [X, ratio, invRadius] using! h

theorem continuous_X : Continuous X :=
  continuous_pi fun i => continuous_pi fun j => continuous_iff_continuousAt.mpr
    fun s => (derivative_X s i j).continuousAt

theorem gram (s : ℝ) : X s * (X s).transpose = !![u s + x s, y s; y s, u s - x s] := by
  have hρ := ρ_sq s
  have htrig := Real.sin_sq_add_cos_sq (θ s)
  have hprod : q s * (u s - x s) = 1 + y s ^ 2 := by
    unfold q
    nlinarith only [u_sq s]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [X, base, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have h := congrArg (fun z : ℝ => ρ s ^ 2 * z) htrig
    change ρ s ^ 2 = u s + x s at hρ
    nlinarith only [h, hρ]
  · simp [X, base, perp, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [(ρ_pos s).ne']
    nlinarith only [congrArg (fun z : ℝ => y s * z) htrig]
  · simp [X, base, perp, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [(ρ_pos s).ne']
    nlinarith only [congrArg (fun z : ℝ => y s * z) htrig]
  · simp [X, base, perp, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    field_simp [(ρ_pos s).ne']
    rw [← hρ] at hprod
    nlinarith only [congrArg (fun z : ℝ => (1 + y s ^ 2) * z) htrig, hprod]

end

end OMA.OrderedExponentialCounterexample

namespace OMA.OrderedExponentialCounterexample

open Function MeasureTheory Set

noncomputable section

def period : ℝ := 2 * Real.pi

def force (s : ℝ) : ℝ := Real.cos s / u s

private def bias (s : ℝ) : ℝ :=
  Real.cos s * (1 / u s - 1 / Real.sqrt 3)

theorem period_pos : 0 < period := by unfold period; positivity

theorem continuous_force : Continuous force :=
  Real.continuous_cos.div continuous_u fun s => (u_pos s).ne'

private theorem continuous_bias : Continuous bias :=
  Real.continuous_cos.mul
    ((continuous_const.div continuous_u fun s => (u_pos s).ne').sub continuous_const)

private theorem bias_nonneg (s : ℝ) : 0 ≤ bias s := by
  unfold bias
  rcases le_total 0 (Real.cos s) with h | h
  · have hroot : u s ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith)
    exact mul_nonneg h (sub_nonneg.mpr (one_div_le_one_div_of_le (u_pos s) hroot))
  · have hroot : Real.sqrt 3 ≤ u s := Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 < Real.sqrt 3 := by positivity
    exact mul_nonneg_of_nonpos_of_nonpos h
      (sub_nonpos.mpr (one_div_le_one_div_of_le hpos hroot))

private theorem bias_pi_pos : 0 < bias Real.pi := by
  have hroot : Real.sqrt 3 < u Real.pi := by
    unfold u
    rw [Real.cos_pi]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have hinv := one_div_lt_one_div_of_lt hpos hroot
  unfold bias
  rw [Real.cos_pi]
  linarith

private theorem bias_integral_pos : 0 < ∫ s in (0 : ℝ)..period, bias s := by
  let V := Function.support bias ∩ Set.Ioo 0 period
  have hVo : IsOpen V := continuous_bias.isOpen_support.inter isOpen_Ioo
  have hVne : V.Nonempty := by
    refine ⟨Real.pi, bias_pi_pos.ne', Real.pi_pos, ?_⟩
    unfold period
    linarith [Real.pi_pos]
  have hVm : 0 < volume V := hVo.measure_pos volume hVne
  have hsub : V ⊆ Function.support bias ∩ Set.Ioc 0 period :=
    Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall bias_nonneg) (continuous_bias.intervalIntegrable _ _)).mpr
      ⟨period_pos, hVm.trans_le (measure_mono hsub)⟩

theorem force_periodic : Function.Periodic force period := by
  intro s
  unfold force period u
  rw [Real.cos_add_two_pi]

def meanForce : ℝ := (∫ s in (0 : ℝ)..period, force s) / period

theorem meanForce_pos : 0 < meanForce := by
  have hc : (∫ s in (0 : ℝ)..period, Real.cos s) = 0 := by
    rw [integral_cos]
    simp [period, Real.sin_two_mul]
  have hdiff : bias = fun s => force s - Real.cos s * (1 / Real.sqrt 3) := by
    funext s
    unfold bias force
    ring
  have h : (∫ s in (0 : ℝ)..period, bias s) = ∫ s in (0 : ℝ)..period, force s := by
    rw [hdiff]
    have hint : IntervalIntegrable (fun s => Real.cos s * (1 / Real.sqrt 3)) volume 0 period :=
      (Real.continuous_cos.mul continuous_const).intervalIntegrable _ _
    calc
      _ = (∫ s in (0 : ℝ)..period, force s) -
          (∫ s in (0 : ℝ)..period, Real.cos s * (1 / Real.sqrt 3)) :=
        intervalIntegral.integral_sub (continuous_force.intervalIntegrable _ _) hint
      _ = _ := by rw [intervalIntegral.integral_mul_const, hc, zero_mul, sub_zero]
  exact div_pos (h ▸ bias_integral_pos) period_pos

def integratedForce (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, force t

theorem derivative_integratedForce (s : ℝ) : HasDerivAt integratedForce (force s) s :=
  intervalIntegral.integral_hasDerivAt_right (continuous_force.intervalIntegrable _ _)
    continuous_force.stronglyMeasurable.stronglyMeasurableAtFilter continuous_force.continuousAt

def centeredPrimitive (s : ℝ) : ℝ := integratedForce s - meanForce * s

private theorem centeredPrimitive_periodic : Function.Periodic centeredPrimitive period := by
  intro s
  have h : integratedForce (s + period) = integratedForce s + integratedForce period := by
    simpa [integratedForce, zero_add] using
      force_periodic.intervalIntegral_add_eq_add 0 s (fun p q => continuous_force.intervalIntegrable p q)
  have hmean : meanForce * period = integratedForce period :=
    div_mul_cancel₀ _ period_pos.ne'
  dsimp [centeredPrimitive]
  rw [h, ← hmean]
  ring

theorem centeredPrimitive_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |centeredPrimitive s| ≤ B := by
  have hF : Continuous integratedForce :=
    continuous_iff_continuousAt.mpr fun s => (derivative_integratedForce s).continuousAt
  have hcont : Continuous centeredPrimitive := hF.sub (continuous_const.mul continuous_id)
  obtain ⟨B, hB⟩ := (centeredPrimitive_periodic.isBounded_of_continuous period_pos.ne' hcont).exists_norm_le
  have hbound (s : ℝ) : |centeredPrimitive s| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB (centeredPrimitive s) (Set.mem_range_self s)
  exact ⟨B, (abs_nonneg _).trans (hbound 0), hbound⟩

theorem primitive_scaled (L t : ℝ) :
    2 * (∫ r in (0 : ℝ)..t, L * a (L * r)) = integratedForce (L * t) := by
  have hderiv (r : ℝ) : HasDerivAt (fun s => integratedForce (L * s)) (L * force (L * r)) r := by
    simpa [mul_comm, Function.comp_def] using! (derivative_integratedForce (L * r)).comp r
      ((hasDerivAt_id r).const_mul L)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hderiv r) (((continuous_const.mul (continuous_force.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 t)
  have hzero : integratedForce (L * 0) = 0 := by simp [integratedForce]
  rw [hzero, sub_zero] at h
  rw [← intervalIntegral.integral_const_mul]
  calc
    (∫ r in (0 : ℝ)..t, 2 * (L * a (L * r))) = ∫ r in (0 : ℝ)..t, L * force (L * r) := by
      apply intervalIntegral.integral_congr
      intro r _
      unfold a force
      field_simp [(u_pos (L * r)).ne']
    _ = integratedForce (L * t) := h

end

end OMA.OrderedExponentialCounterexample

namespace OMA.OrderedExponentialCounterexample

open MeasureTheory

noncomputable section

def average (g : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, g t

def variance (g : ℝ → ℝ) : ℝ := average (fun t => g t ^ 2) - (average g) ^ 2

theorem average_const (d : ℝ) : average (fun _ => d) = d := by
  simp [average]

theorem average_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t + g t) = average f + average g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem average_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t - g t) = average f - average g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem average_const_mul (d : ℝ) (g : ℝ → ℝ) :
    average (fun t => d * g t) = d * average g := intervalIntegral.integral_const_mul _ _

theorem average_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℝ, f t ≤ g t) : average f ≤ average g :=
  intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun t _ => h t

theorem variance_eq_average_sq {g : ℝ → ℝ} (hg : Continuous g) :
    variance g = average (fun t => (g t - average g) ^ 2) := by
  have hpoly : (fun t => (g t - average g) ^ 2) =
      fun t => (g t ^ 2 - (2 * average g) * g t) + (average g) ^ 2 := by
    funext t
    ring
  rw [hpoly, average_add (f := fun t => g t ^ 2 - (2 * average g) * g t)
    (g := fun _ => (average g) ^ 2) ((hg.pow 2).sub (continuous_const.mul hg)) continuous_const,
    average_sub (f := fun t => g t ^ 2) (g := fun t => (2 * average g) * g t)
      (hg.pow 2) (continuous_const.mul hg), average_const_mul, average_const]
  unfold variance
  ring

theorem variance_nonneg {g : ℝ → ℝ} (hg : Continuous g) : 0 ≤ variance g := by
  rw [variance_eq_average_sq hg]
  have h := average_mono (f := fun _ => 0) continuous_const
    ((hg.sub continuous_const).pow 2) fun t => sq_nonneg (g t - average g)
  simpa only [average_const] using! h

private theorem average_coordinate : average (fun t => t) = 1 / 2 := by
  unfold average
  rw [integral_id]
  norm_num

private theorem average_centered_coordinate_sq : average (fun t => (t - 1 / 2) ^ 2) = 1 / 12 := by
  have hpoly : (fun t : ℝ => (t - 1 / 2) ^ 2) = fun t => t ^ 2 - t + 1 / 4 := by
    funext t
    ring
  rw [hpoly, average_add (f := fun t => t ^ 2 - t) (g := fun _ => 1 / 4)
      ((continuous_id.pow 2).sub continuous_id) continuous_const,
    average_sub (f := fun t => t ^ 2) (g := fun t => t) (continuous_id.pow 2) continuous_id,
    average_const, average_coordinate]
  unfold average
  rw [integral_pow]
  norm_num

theorem variance_growing_additive {h : ℝ → ℝ} (hh : Continuous h) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ t, |h t| ≤ B) (d : ℝ) :
    d ^ 2 / 24 - 4 * B ^ 2 ≤ variance (fun t => d * t + h t) := by
  let g := fun t : ℝ => d * t + h t
  have hg : Continuous g := (continuous_const.mul continuous_id).add hh
  have hmean : average g = d / 2 + average h := by
    dsimp [g]
    rw [average_add (f := fun t => d * t) (continuous_const.mul continuous_id) hh,
      average_const_mul, average_coordinate]
    ring
  have havg : |average h| ≤ B := by
    have hlo := average_mono (f := fun _ => -B) continuous_const hh fun t => (abs_le.mp (hbound t)).1
    have hhi := average_mono hh (g := fun _ => B) continuous_const fun t => (abs_le.mp (hbound t)).2
    rw [average_const] at hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hpoint (t : ℝ) :
      (d ^ 2 / 2) * (t - 1 / 2) ^ 2 - 4 * B ^ 2 ≤ (g t - average g) ^ 2 := by
    let v := d * (t - 1 / 2)
    let w := h t - average h
    have heq : g t - average g = v + w := by rw [hmean]; dsimp [g, v, w]; ring
    have hwabs : |w| ≤ 2 * B := by
      have hi := (abs_sub (h t) (average h)).trans (add_le_add (hbound t) havg)
      linarith
    have hwsq : w ^ 2 ≤ (2 * B) ^ 2 := by
      apply (sq_le_sq).2
      rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * B)]
    rw [heq]
    have hv : (d ^ 2 / 2) * (t - 1 / 2) ^ 2 = v ^ 2 / 2 := by dsimp [v]; ring
    rw [hv]
    nlinarith only [hwsq, sq_nonneg (v + 2 * w)]
  rw [variance_eq_average_sq hg]
  calc
    d ^ 2 / 24 - 4 * B ^ 2 = average (fun t : ℝ => (d ^ 2 / 2) * (t - 1 / 2) ^ 2 - 4 * B ^ 2) := by
      rw [average_sub (f := fun t => (d ^ 2 / 2) * (t - 1 / 2) ^ 2) (g := fun _ => 4 * B ^ 2)
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
        continuous_const, average_const_mul, average_centered_coordinate_sq, average_const]
      ring
    _ ≤ average (fun t => (g t - average g) ^ 2) :=
      average_mono ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).sub continuous_const)
        ((hg.sub continuous_const).pow 2) hpoint

end

end OMA.OrderedExponentialCounterexample

namespace OMA.OrderedExponentialCounterexample

open MeasureTheory
open scoped Matrix.Norms.Elementwise

noncomputable section

private def aScaled (L t : ℝ) : ℝ := L * a (L * t)

private def bScaled (L t : ℝ) : ℝ := L * b (L * t)

private theorem continuous_scale (L : ℝ) : Continuous (fun t : ℝ => L * t) :=
  continuous_const.mul continuous_id

private theorem continuous_aScaled (L : ℝ) : Continuous (aScaled L) :=
  continuous_const.mul (continuous_a.comp (continuous_scale L))

private theorem continuous_bScaled (L : ℝ) : Continuous (bScaled L) :=
  continuous_const.mul (continuous_b.comp (continuous_scale L))

private theorem ordered_exponential (L : ℝ) :
    OMA.S_mo_465870.IsOrderedExponential (aScaled L) (bScaled L) (fun t => X (L * t)) := by
  refine ⟨(continuous_X.comp (continuous_scale L)).continuousOn, ?_, ?_⟩
  · simpa only [mul_zero] using X_zero
  · intro t _ i j
    have hcoef : OMA.S_mo_465870.coefficient (aScaled L) (bScaled L) t =
        L • coefficient (L * t) := by
      ext i' j'
      fin_cases i' <;> fin_cases j' <;>
        simp [OMA.S_mo_465870.coefficient, coefficient, aScaled, bScaled, Matrix.smul_apply]
    rw [hcoef, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hd := (derivative_X (L * t) i j).comp t ((hasDerivAt_id t).const_mul L)
    simpa only [id_eq, mul_one, mul_comm, Function.comp_def] using! hd.hasDerivWithinAt

private def diagonalSign : OMA.S_mo_465870.Mat := !![1, 0; 0, -1]

private def swapMatrix : OMA.S_mo_465870.Mat := !![0, 1; 1, 0]

private theorem gram_expansion (s : ℝ) : X s * (X s).transpose =
    u s • (1 : OMA.S_mo_465870.Mat) + x s • diagonalSign + y s • swapMatrix := by
  rw [gram]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalSign, swapMatrix, Matrix.add_apply, Matrix.smul_apply] <;> ring

private theorem determinant_le_nine (L : ℝ) :
    OMA.S_mo_465870.determinantIntegral (fun t => X (L * t)) ≤ 9 := by
  let U := fun t : ℝ => u (L * t)
  let V := fun t : ℝ => x (L * t)
  let W := fun t : ℝ => y (L * t)
  have hU : Continuous U := continuous_u.comp (continuous_scale L)
  have hV : Continuous V := Real.continuous_sin.comp (continuous_scale L)
  have hW : Continuous W := (continuous_const.sub Real.continuous_cos).comp (continuous_scale L)
  have hM : (∫ t in (0 : ℝ)..1, X (L * t) * (X (L * t)).transpose) =
      average U • (1 : OMA.S_mo_465870.Mat) + average V • diagonalSign + average W • swapMatrix := by
    simp only [gram_expansion]
    change (∫ t in (0 : ℝ)..1,
      U t • (1 : OMA.S_mo_465870.Mat) + V t • diagonalSign + W t • swapMatrix) = _
    have h₁ : Continuous (fun t => U t • (1 : OMA.S_mo_465870.Mat)) := hU.smul continuous_const
    have h₂ : Continuous (fun t => V t • diagonalSign) := hV.smul continuous_const
    have h₃ : Continuous (fun t => W t • swapMatrix) := hW.smul continuous_const
    have h₁₂ : Continuous (fun t => U t • (1 : OMA.S_mo_465870.Mat) + V t • diagonalSign) :=
      h₁.add h₂
    rw [intervalIntegral.integral_add (h₁₂.intervalIntegrable 0 1) (h₃.intervalIntegrable 0 1),
      intervalIntegral.integral_add (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_smul_const, average]
  have hmlo : 0 ≤ average U := by
    simpa only [average_const] using
      average_mono (f := fun _ => 0) continuous_const hU fun t => (u_pos (L * t)).le
  have hmhi : average U ≤ 3 := by
    simpa only [average_const] using
      average_mono hU (g := fun _ => 3) continuous_const fun t => u_le_three (L * t)
  have hsq : average U ^ 2 ≤ (3 : ℝ) ^ 2 := (sq_le_sq₀ hmlo (by norm_num)).2 hmhi
  unfold OMA.S_mo_465870.determinantIntegral
  rw [hM, Matrix.det_fin_two]
  simp [diagonalSign, swapMatrix, Matrix.add_apply, Matrix.smul_apply]
  nlinarith only [hsq, sq_nonneg (average V), sq_nonneg (average W)]

private theorem continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (OMA.S_mo_465870.primitive f) := by
  apply continuous_const.mul
  exact continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).continuousAt

private theorem counterexample : ∃ L : ℝ,
    OMA.S_mo_465870.determinantIntegral (fun t => X (L * t)) <
      1 + OMA.S_mo_465870.secondCoefficient (aScaled L) (bScaled L) := by
  obtain ⟨B, hB, hbnd⟩ := centeredPrimitive_bounded
  let L := 20 * (B + 1) / meanForce
  have hL : meanForce * L = 20 * (B + 1) := by
    dsimp [L]
    field_simp [meanForce_pos.ne']
  have hcont : Continuous (fun t => centeredPrimitive (L * t)) := by
    have hF : Continuous integratedForce := continuous_iff_continuousAt.mpr
      fun s => (derivative_integratedForce s).continuousAt
    exact (hF.sub (continuous_const.mul continuous_id)).comp (continuous_scale L)
  have ha : OMA.S_mo_465870.primitive (aScaled L) =
      fun t => (meanForce * L) * t + centeredPrimitive (L * t) := by
    funext t
    change 2 * (∫ r in (0 : ℝ)..t, L * a (L * r)) = _
    rw [primitive_scaled]
    unfold centeredPrimitive
    ring
  have hvar := variance_growing_additive hcont hB (fun t => hbnd (L * t)) (meanForce * L)
  change (meanForce * L) ^ 2 / 24 - 4 * B ^ 2 ≤
    OMA.S_mo_465870.unitVariance (fun t => (meanForce * L) * t + centeredPrimitive (L * t)) at hvar
  rw [← ha, hL] at hvar
  have hb : 0 ≤ OMA.S_mo_465870.unitVariance (OMA.S_mo_465870.primitive (bScaled L)) :=
    variance_nonneg (continuous_primitive (continuous_bScaled L))
  refine ⟨L, ?_⟩
  unfold OMA.S_mo_465870.secondCoefficient
  nlinarith only [determinant_le_nine L, hvar, hb, sq_nonneg B, hB]

end

end OMA.OrderedExponentialCounterexample

open OMA.OrderedExponentialCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465870.main) := by
  intro h
  obtain ⟨L, hL⟩ := counterexample
  exact (not_lt_of_ge
    (h (aScaled L) (bScaled L) (continuous_aScaled L).continuousOn
      (continuous_bScaled L).continuousOn (fun t => X (L * t)) (ordered_exponential L))) hL
