import Target

open Finset Set Filter
open scoped Topology

noncomputable def wuL (x : ℝ) := x * Real.log x

noncomputable def wuF (x y : ℝ) := wuL (x+y) - wuL x - wuL y

lemma wuL_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt wuL (Real.log x + 1) x := by
  unfold wuL
  convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne') using 1
  simp [hx.ne']

lemma wuMono {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ z, HasDerivAt f z t ∧ 0 ≤ z) : f a ≤ f b := by
  have hc : ContinuousOn f (Icc a b) := fun x hx =>
    (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc ?_ ?_
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨z,hz,hle⟩ := h x (interior_subset hx)
    rwa [hz.deriv]

lemma wuAnti {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ z, HasDerivAt f z t ∧ z ≤ 0) : f b ≤ f a := by
  apply neg_le_neg_iff.mp
  refine wuMono (f := fun t => -f t) hab ?_
  intro t ht
  obtain ⟨z,hz,hle⟩ := h t ht
  exact ⟨-z, hz.neg, neg_nonneg.mpr hle⟩

lemma wuRatio {r : ℝ} (hr : 1 ≤ r) :
    r * Real.log (1+1/r) ≤ Real.log (1+r) := by
  have h : (fun t : ℝ => Real.log (1+t) - t * Real.log (1+1/t)) 1 ≤
      Real.log (1+r) - r * Real.log (1+1/r) := by
    refine wuMono (f := fun t => Real.log (1+t) - t * Real.log (1+1/t)) hr ?_
    intro t ht
    have ht1 := ht.1
    have hp : 0 < t := by linarith
    have hi := hasDerivAt_id' t
    refine ⟨_, ((hi.const_add 1).log (by positivity)).sub
      (hi.mul ((((hasDerivAt_const t (1:ℝ)).div hi hp.ne').const_add 1).log
        (by dsimp; positivity))), ?_⟩
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+1/t by positivity)
    have he : 1/t ≤ 2/(1+t) := by field_simp; linarith
    convert (sub_nonneg.mpr (show Real.log (1+1/t) ≤ 2/(1+t) by linarith)) using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  simpa using h

-- For fixed product, increasing the larger argument decreases the loss.
lemma wuEdge {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ 1) :
    wuF 1 (x*y) ≤ wuF x y := by
  have hx' := hy.trans_le hyx
  let p := x*y
  have hp : 0 < p := by unfold p; positivity
  have h : wuF 1 (p/1) ≤ wuF x (p/x) := by
    refine wuAnti (f := fun t => wuF t (p/t)) hx ?_
    intro t ht
    have ht' := hx'.trans_le ht.1
    let b := p/t
    have hb : 0 < b := by unfold b; positivity
    have hbt : b ≤ t := by
      apply (div_le_iff₀ ht').mpr
      exact mul_le_mul ht.1 (hyx.trans ht.1) hy.le ht'.le
    have hlog := wuRatio ((one_le_div hb).mpr hbt)
    rw [show 1+t/b = (t+b)/b by field_simp; ring,
        show 1+1/(t/b) = (t+b)/t by field_simp,
        Real.log_div (by positivity) hb.ne', Real.log_div (by positivity) ht'.ne'] at hlog
    have dg : HasDerivAt (fun t => p/t) (-b/t) t := by
      convert (hasDerivAt_const t p).div (hasDerivAt_id' t) ht'.ne' using 1
      unfold b
      field_simp
      ring
    have da := (wuL_deriv (add_pos ht' hb)).comp t ((hasDerivAt_id' t).add dg)
    have db := (wuL_deriv hb).comp t dg
    refine ⟨_, (da.sub (wuL_deriv ht')).sub db, ?_⟩
    have hh := mul_le_mul_of_nonneg_left hlog hb.le
    field_simp at hh ⊢
    linarith
  simpa [p, hx'.ne'] using h

noncomputable def wuSlope (x : ℝ) := Real.log (1+x)/x

lemma wuSlope_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : wuSlope y ≤ wuSlope x := by
  apply wuAnti h
  intro t ht
  have hp := hx.trans_le ht.1
  have hi := hasDerivAt_id' t
  refine ⟨_, (((hi.const_add 1).log (by positivity)).div hi hp.ne'), ?_⟩
  have hl := Real.one_sub_inv_le_log_of_pos (show 0 < 1+t by positivity)
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
  field_simp at hl ⊢
  linarith

noncomputable def wuAux (c x : ℝ) := wuF 1 x / x + wuSlope c * Real.log x

lemma wuAux_deriv (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (wuAux c) ((wuSlope c - wuSlope t)/t) t := by
  have hi := hasDerivAt_id' t
  have ha := ((wuL_deriv (show 0 < 1+t by positivity)).comp t (hi.const_add 1))
  have hb := (((ha.sub_const (wuL 1)).sub (wuL_deriv ht)).div hi ht.ne').add
    ((Real.hasDerivAt_log ht.ne').const_mul (wuSlope c))
  convert hb using 1
  · rfl
  simp [Function.comp_apply, wuL, wuSlope]
  field_simp
  ring

lemma wuTangent {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    wuF 1 c / c * t + wuSlope c * (Real.log c * t - wuL t) ≤ wuF 1 t := by
  have h : wuAux c c ≤ wuAux c t := by
    rcases le_total c t with h | h
    · refine wuMono h ?_
      intro z hz
      have hp := hc.trans_le hz.1
      exact ⟨_, wuAux_deriv c hp, div_nonneg (sub_nonneg.mpr (wuSlope_anti hc hz.1)) hp.le⟩
    · refine wuAnti h ?_
      intro z hz
      have hp := ht.trans_le hz.1
      exact ⟨_, wuAux_deriv c hp, div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (wuSlope_anti hp hz.2)) hp.le⟩
  unfold wuAux at h
  have g := mul_le_mul_of_nonneg_right h ht.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ ht.ne'] at g
  change _ * t + _ * (_ - t * Real.log t) ≤ _
  linarith

lemma wuScalar {x y c : ℝ} (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    wuF 1 c / c * (x*y) + wuSlope c * (Real.log c * (x*y) - wuL x*y - x*wuL y) ≤ wuF x y := by
  rcases hx.1.eq_or_lt with e | xp
  · simp [← e, wuF, wuL]
  rcases hy.1.eq_or_lt with e | yp
  · simp [← e, wuF, wuL]
  have h := wuTangent hc (mul_pos xp yp)
  rw [show wuL (x*y) = wuL x * y + x * wuL y by
    unfold wuL; rw [Real.log_mul xp.ne' yp.ne']; ring, ← sub_sub] at h
  apply h.trans
  rcases le_total y x with h | h
  · exact wuEdge yp h hx.2
  · rw [mul_comm, show wuF x y = wuF y x by unfold wuF; rw [add_comm]; ring]
    exact wuEdge xp h hy.2

-- A three-lines argument for a complex array with prescribed real marginals.
open Complex.HadamardThreeLines

variable {d : ℕ}

lemma wuStrip {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1) (h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ 1)
    (he : F 0 = 1) {D : ℂ} (hD : HasDerivAt F D 0) : D.re ≤ 0 := by
  have hd : HasDerivAt (fun x : ℝ => (F x).re) D.re 0 :=
    HasDerivAt.real_of_complex (by rw [Complex.ofReal_zero]; exact hD)
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hlt
  have hz : (x:ℂ) ∈ verticalClosedStrip 0 1 := ⟨le_of_lt hx, le_of_lt hlt⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hf.diffContOnCl hb
    (a := 1) (b := 1) h0 h1
  simp only [Real.one_rpow, one_mul] at h
  simp only [smul_eq_mul, zero_add, Complex.ofReal_zero, he, Complex.one_re]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hx))
    (sub_nonpos.mpr ((Complex.re_le_norm _).trans h))

noncomputable def wuSum (m : Fin d → Fin d → ℂ) (w : Fin d → Fin d → ℝ) (z : ℂ) :=
  ∑ a, ∑ b, m a b * Complex.exp ((w a b : ℂ) * z)

lemma wuSum_deriv (m : Fin d → Fin d → ℂ) (w : Fin d → Fin d → ℝ) (z : ℂ) :
    HasDerivAt (wuSum m w)
      (∑ a, ∑ b, m a b * (Complex.exp ((w a b : ℂ) * z) * ((w a b : ℂ) * 1))) z := by
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  exact (((hasDerivAt_id' z).const_mul (w a b : ℂ)).cexp).const_mul (m a b)

lemma wuSum_bdd (m : Fin d → Fin d → ℂ) (w : Fin d → Fin d → ℝ) :
    BddAbove ((norm ∘ wuSum m w) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ a, ∑ b, ‖m a b‖ * Real.exp |w a b|, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply norm_sum_le_of_le
  intro a _
  apply norm_sum_le_of_le
  intro b _
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hz.2)

noncomputable def wuW (c : ℝ) (p q : Fin d → ℝ) (a b : Fin d) :=
  (Real.log (p a) + Real.log (q b) - Real.log c)/2

lemma wuExp (x y c : ℝ) (z : ℂ) :
    Complex.exp (((((x+y-c)/2:ℝ) : ℂ)) * z) =
      Complex.exp (((x:ℂ)-(c:ℂ))/2 * z) * Complex.exp ((y:ℂ)/2 * z) := by
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma wuRight {x y c : ℝ} {m z : ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (hm : ‖m‖^2 ≤ c*x*y) (hz : z.re = 1) :
    ‖m * Complex.exp (((((Real.log x + Real.log y - Real.log c)/2:ℝ) : ℂ)) * z)‖ ≤ x*y := by
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, hz, mul_one]
  rcases hx.eq_or_lt with h | h
  · rw [← h] at hm ⊢
    simp [show ‖m‖ = 0 by nlinarith]
  rcases hy.eq_or_lt with g | g
  · rw [← g] at hm ⊢
    simp [show ‖m‖ = 0 by nlinarith]
  have he : Real.exp ((Real.log x + Real.log y - Real.log c)/2)^2 = x*y/c := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_sub, Real.exp_add, Real.exp_log h, Real.exp_log g, Real.exp_log hc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, he]
  convert mul_le_mul_of_nonneg_right hm (show 0 ≤ x*y/c by positivity) using 1
  field_simp

lemma wuEntropy {c : ℝ} (hc : 0 < c) {p q : Fin d → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ b, 0 ≤ q b) (sp : ∑ a, p a = 1) (sq : ∑ b, q b = 1)
    (m : Fin d → Fin d → ℂ)
    (hr : ∀ a, ∑ b, m a b = (p a : ℂ)) (hs : ∀ b, ∑ a, m a b = (q b : ℂ))
    (hm : ∀ a b, ‖m a b‖^2 ≤ c * p a * q b)
    (hu : ∀ X Y : Fin d → ℂ, (∀ a, ‖X a‖ = 1) → (∀ b, ‖Y b‖ = 1) →
      ‖∑ a, ∑ b, m a b * (X a * Y b)‖ ≤ 1) :
    (∑ a, wuL (p a)) + (∑ b, wuL (q b)) ≤ Real.log c := by
  let w := wuW c p q
  have hf : Differentiable ℂ (wuSum m w) := fun z => (wuSum_deriv m w z).differentiableAt
  have h0 (z : ℂ) (hz : z.re = 0) : ‖wuSum m w z‖ ≤ 1 := by
    simp only [wuSum, w, wuW, wuExp]
    apply hu (fun a => Complex.exp (((Real.log (p a) : ℂ) - (Real.log c : ℂ))/2*z))
      (fun b => Complex.exp ((Real.log (q b) : ℂ)/2*z))
    all_goals intro i; simp [Complex.norm_exp, Complex.mul_re, hz]
  have h1 (z : ℂ) (hz : z.re = 1) : ‖wuSum m w z‖ ≤ 1 := by
    have h : ∑ a, ∑ b, p a*q b = 1 := by simp only [← Finset.mul_sum, sq, mul_one, sp]
    rw [← h]
    exact norm_sum_le_of_le _ (fun a _ => norm_sum_le_of_le _ (fun b _ =>
      wuRight (hp a) (hq b) hc (hm a b) hz))
  have he : wuSum m w 0 = 1 := by simp [wuSum, hr, ← Complex.ofReal_sum, sp]
  have h := wuStrip hf (wuSum_bdd m w) h0 h1 he (wuSum_deriv m w 0)
  have hrow (a : Fin d) : ∑ b, (m a b).re = p a := by rw [← Complex.re_sum, hr]; rfl
  have hcol (b : Fin d) : ∑ a, (m a b).re = q b := by rw [← Complex.re_sum, hs]; rfl
  have H : ∑ a, ∑ b, (m a b).re * Real.log (q b) = ∑ b, wuL (q b) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, wuL]
  simp only [mul_zero, Complex.exp_zero, one_mul, mul_one, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, w, wuW, ← mul_div_assoc,
    mul_sub, mul_add, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  rw [H] at h
  simp only [← Finset.sum_mul, hrow, sp, one_mul] at h
  unfold wuL at *
  linarith

lemma wuLoss {c : ℝ} (hc : 0 < c) {p q : Fin d → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ b, 0 ≤ q b) (sp : ∑ a, p a = 1) (sq : ∑ b, q b = 1)
    (he : (∑ a, wuL (p a)) + (∑ b, wuL (q b)) ≤ Real.log c) :
    wuF 1 c / c ≤ ∑ a, ∑ b, wuF (p a) (q b) := by
  have h (a b : Fin d) := wuScalar hc
    (show p a ∈ Icc (0:ℝ) 1 from ⟨hp a, (single_le_sum (fun i _ => hp i) (mem_univ a)).trans sp.le⟩)
    (show q b ∈ Icc (0:ℝ) 1 from ⟨hq b, (single_le_sum (fun i _ => hq i) (mem_univ b)).trans sq.le⟩)
  have g := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => h a b))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sp, sq, mul_one, one_mul] at g
  refine le_trans ?_ g
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hc.le) (by linarith)

open Matrix
open scoped MatrixOrder ComplexOrder

abbrev WuVec (d : ℕ) := Fin d → ℂ
abbrev WuMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev WuBasis (d : ℕ) := Fin d → WuVec d

noncomputable def wuIP (x y : WuVec d) := ∑ i, star (x i) * y i

def wuON (u : WuBasis d) := ∀ i j, wuIP (u i) (u j) = if i = j then 1 else 0

noncomputable def wuEval (ρ : WuMat d) (x : WuVec d) :=
  ∑ i, ∑ j, star (x i) * ρ i j * x j

def wuDensity (ρ : WuMat d) := (∀ i j, ρ i j = star (ρ j i)) ∧
  (∑ i, ρ i i) = 1 ∧ (∀ x : WuVec d, 0 ≤ (wuEval ρ x).re)

noncomputable def wuSq (x : WuVec d) := ∑ i, ‖x i‖^2

lemma wuSelf (x : WuVec d) : wuIP x x = (wuSq x : ℂ) := by
  simp only [wuIP, wuSq, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj,
    Complex.star_def, mul_comm]

lemma wuCS (x y : WuVec d) : ‖wuIP x y‖^2 ≤ wuSq x * wuSq y := by
  have h : ‖wuIP x y‖ ≤ ∑ i, ‖x i‖*‖y i‖ := by
    apply norm_sum_le_of_le
    intro i _
    simp
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))

lemma wuEval_mul (ρ : WuMat d) (x : WuVec d) :
    wuEval ρ x = star x ⬝ᵥ (ρ *ᵥ x) := by
  simp [wuEval, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma wuFactor (ρ : WuMat d) (h : wuDensity ρ) : ∃ R : WuMat d, ρ = Rᴴ * R := by
  have hs : ρ.IsHermitian := by
    ext i j
    exact (h.1 i j).symm
  have hp : ρ.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, fun x => ?_⟩
    rw [← wuEval_mul]
    have he : star (wuEval ρ x) = wuEval ρ x := by
      simp only [wuEval, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← h.1 i j, mul_assoc]
    have hi := congrArg Complex.im he
    simp at hi
    exact ⟨h.2.2 x, by simp; linarith⟩
  let R := CFC.sqrt ρ
  have hr : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  exact ⟨R, by rw [hr]; exact (CFC.sqrt_mul_sqrt_self ρ hp.nonneg).symm⟩

lemma wuEval_sq (R : WuMat d) (x : WuVec d) :
    wuEval (Rᴴ * R) x = (wuSq (R *ᵥ x) : ℂ) := by
  rw [wuEval_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← wuSelf]
  have he : star x ᵥ* Rᴴ = star (R *ᵥ x) := by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, mul_comm]
  rw [he]
  rfl

lemma wuComplete {u : WuBasis d} (hu : wuON u) (i j : Fin d) :
    ∑ a, u a i * star (u a j) = if i = j then 1 else 0 := by
  let U : WuMat d := Matrix.of fun i a => u a i
  have he : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.one_apply]
    exact hu a b
  have h := congrArg (fun M : WuMat d => M i j) (mul_eq_one_comm.mp he)
  simpa [Matrix.one_apply, Matrix.mul_apply, U] using h

-- The matrices (R u_a) u_a* sum to R and are pairwise orthogonal.
noncomputable def wuPart (R : WuMat d) (x : WuVec d) (i j : Fin d) :=
  (R *ᵥ x) i * star (x j)

lemma wuParts (R : WuMat d) {u : WuBasis d} (hu : wuON u) (i j : Fin d) :
    ∑ a, wuPart R (u a) i j = R i j := by
  simp only [wuPart, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, wuComplete hu]
  simp

noncomputable def wuCross (R : WuMat d) (x y : WuVec d) :=
  wuIP x y * wuIP (R *ᵥ y) (R *ᵥ x)

lemma wuPair (R : WuMat d) (x y : WuVec d) :
    wuCross R x y = ∑ i, ∑ j, wuPart R x i j * star (wuPart R y i j) := by
  unfold wuCross wuIP
  rw [mul_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [wuPart, star_mul, star_star]
  ring

lemma wuDiag (R : WuMat d) {u : WuBasis d} (hu : wuON u) (a b : Fin d) :
    wuCross R (u a) (u b) = if a = b then (wuSq (R *ᵥ u a) : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    simp [wuCross, hu a a, wuSelf (R *ᵥ u a)]
  · simp [wuCross, hu a b, h]

lemma wuRow (R : WuMat d) {u v : WuBasis d} (hu : wuON u) (hv : wuON v) (a : Fin d) :
    ∑ b, wuCross R (u a) (v b) = (wuSq (R *ᵥ u a) : ℂ) := by
  have h (w : WuBasis d) (hw : wuON w) :
      ∑ b, wuCross R (u a) (w b) = ∑ i, ∑ j, wuPart R (u a) i j * star (R i j) := by
    simp only [wuPair]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← star_sum, wuParts R hw]
  rw [h v hv, ← h u hu]
  simp [wuDiag R hu]

lemma wuCol (R : WuMat d) {u v : WuBasis d} (hu : wuON u) (hv : wuON v) (b : Fin d) :
    ∑ a, wuCross R (u a) (v b) = (wuSq (R *ᵥ v b) : ℂ) := by
  have h (a : Fin d) : wuCross R (u a) (v b) = star (wuCross R (v b) (u a)) := by
    simp only [wuPair, star_sum, star_mul, star_star]
  simp only [h, ← star_sum, wuRow R hv hu]
  simp

noncomputable def wuWave (R : WuMat d) (u : WuBasis d) (X : WuVec d) (i j : Fin d) :=
  ∑ a, X a * wuPart R (u a) i j

lemma wuPairing (R : WuMat d) (u v : WuBasis d) (X Y : WuVec d) :
    ∑ a, ∑ b, wuCross R (u a) (v b) * (X a * star (Y b)) =
      ∑ i, ∑ j, wuWave R u X i j * star (wuWave R v Y i j) := by
  have h (a b i j : Fin d) : wuPart R (u a) i j * star (wuPart R (v b) i j) *
      (X a * star (Y b)) =
      X a * wuPart R (u a) i j * star (Y b * wuPart R (v b) i j) := by rw [star_mul]; ring
  simp only [wuPair, Finset.sum_mul, h]
  conv =>
    lhs
    arg 2
    ext a
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, wuWave]

lemma wuWave_sq (R : WuMat d) {u : WuBasis d} (hu : wuON u) {X : WuVec d}
    (hx : ∀ a, ‖X a‖ = 1) :
    ∑ i, ∑ j, ‖wuWave R u X i j‖^2 = ∑ a, wuSq (R *ᵥ u a) := by
  apply Complex.ofReal_injective
  have h (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * star z := by
    rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
  have he (a : Fin d) : X a * star (X a) = 1 := by rw [← h, hx]; norm_num
  simp only [Complex.ofReal_sum, h, ← wuPairing, wuDiag R hu]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he, mul_one]

lemma wuMass (R : WuMat d) (hR : ∑ i, (Rᴴ * R) i i = 1) {u : WuBasis d} (hu : wuON u) :
    ∑ a, wuSq (R *ᵥ u a) = 1 := by
  rw [← wuWave_sq R hu (X := fun _ => 1) (by simp)]
  simp only [wuWave, one_mul, wuParts R hu]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← hR, Finset.sum_comm (f := fun i j => ‖R i j‖^2)]
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, mul_comm]

lemma wuPhase (R : WuMat d) (hR : ∑ i, (Rᴴ * R) i i = 1)
    {u v : WuBasis d} (hu : wuON u) (hv : wuON v) (X Y : WuVec d)
    (hx : ∀ a, ‖X a‖ = 1) (hy : ∀ a, ‖Y a‖ = 1) :
    ‖∑ a, ∑ b, wuCross R (u a) (v b) * (X a * Y b)‖ ≤ 1 := by
  let Z : WuVec d := fun b => star (Y b)
  have hz : ∀ b, ‖Z b‖ = 1 := by simp [Z, hy]
  have h := wuPairing R u v X Z
  simp only [show ∀ b, star (Z b) = Y b from fun b => star_star _] at h
  rw [h]
  have ha := (wuWave_sq R hu hx).trans (wuMass R hR hu)
  have hb := (wuWave_sq R hv hz).trans (wuMass R hR hv)
  refine le_trans (b := ∑ i, ∑ j, (‖wuWave R u X i j‖^2 + ‖wuWave R v Z i j‖^2)/2) ?_ ?_
  · apply norm_sum_le_of_le
    intro i _
    apply norm_sum_le_of_le
    intro j _
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖wuWave R u X i j‖ - ‖wuWave R v Z i j‖)]
  · simp only [← Finset.sum_div, Finset.sum_add_distrib, ha, hb]
    norm_num

lemma wuBound {u v : WuBasis d} (hu : wuON u) (hv : wuON v)
    {c : ℝ} (hc : 0 < c) (huv : ∀ a b, Complex.normSq (wuIP (u a) (v b)) = c)
    (R : WuMat d) (hR : ∑ i, (Rᴴ * R) i i = 1) :
    wuF 1 c / c ≤ ∑ a, ∑ b, wuF (wuSq (R *ᵥ u a)) (wuSq (R *ᵥ v b)) := by
  have hp (x : WuVec d) : 0 ≤ wuSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sp := wuMass R hR hu
  have sq := wuMass R hR hv
  apply wuLoss hc (fun _ => hp _) (fun _ => hp _) sp sq
  refine wuEntropy hc (fun _ => hp _) (fun _ => hp _) sp sq
    (fun a b => wuCross R (u a) (v b)) (wuRow R hu hv) (wuCol R hu hv) ?_ (wuPhase R hR hu hv)
  intro a b
  rw [wuCross, norm_mul, mul_pow, Complex.sq_norm, huv, mul_assoc, mul_comm (wuSq _)]
  exact mul_le_mul_of_nonneg_left (wuCS _ _) hc.le

noncomputable def wuTerm (x : ℝ) := -wuL x / Real.log 2
noncomputable def wuBin (x : ℝ) := wuTerm x + wuTerm (1-x)
noncomputable def wuBench (c : ℝ) := wuBin ((1+c)/2) - wuBin c / 2

noncomputable def wuScore (p q : Fin d → ℝ) :=
  (∑ a, ∑ b, wuTerm ((p a / d + q b / d)/2)) -
    ((∑ a, ∑ _ : Fin d, wuTerm (p a / d)) + (∑ _ : Fin d, ∑ b, wuTerm (q b / d))) / 2

lemma wuScale (x : ℝ) {t : ℝ} (ht : 0 < t) :
    wuL (x/t) = (wuL x - x * Real.log t)/t := by
  by_cases h : x = 0
  · simp [wuL, h]
  unfold wuL
  rw [Real.log_div h ht.ne']
  ring

lemma wuBenchmark (c : ℝ) : wuBench c = 1 - wuF 1 c / (2 * Real.log 2) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold wuBench wuBin wuTerm wuF
  rw [show 1 - (1+c)/2 = (1-c)/2 by ring, wuScale _ (by norm_num : (0:ℝ) < 2),
    wuScale _ (by norm_num : (0:ℝ) < 2), show wuL 1 = 0 by simp [wuL]]
  field_simp
  ring

lemma wuCell (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    wuTerm ((x/t+y/t)/2) - (wuTerm (x/t)+wuTerm (y/t))/2 =
    (x+y)/(2*t) - wuF x y / (2*t*Real.log 2) := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold wuTerm wuF
  rw [← add_div, wuScale _ (by norm_num : (0:ℝ) < 2), wuScale _ ht, wuScale _ ht, wuScale _ ht]
  field_simp
  ring

lemma wuScore_eq (hd : 0 < d) {p q : Fin d → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    wuScore p q = 1 - (∑ a, ∑ b, wuF (p a) (q b)) / (2*d*Real.log 2) := by
  have ht : (0:ℝ) < d := by positivity
  have he : (∑ a, ∑ b, (p a + q b)) = 2*(d:ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, ← Finset.mul_sum, hp, hq]
    ring
  have hs := congrArg (fun g : Fin d → Fin d → ℝ => ∑ a, ∑ b, g a b)
    (show (fun a b => wuTerm ((p a/d+q b/d)/2) - (wuTerm (p a/d)+wuTerm (q b/d))/2) =
      (fun a b => (p a+q b)/(2*d) - wuF (p a) (q b)/(2*d*Real.log 2)) from
        funext fun a => funext fun b => wuCell _ _ ht)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div] at hs
  rw [he, div_self (by positivity)] at hs
  simpa only [wuScore, Finset.sum_add_distrib] using hs

lemma wuUpper (hd : 0 < d) {u v : WuBasis d} (hu : wuON u) (hv : wuON v)
    (huv : ∀ a b, Complex.normSq (wuIP (u a) (v b)) = 1/(d:ℝ))
    (ρ : WuMat d) (hρ : wuDensity ρ) :
    wuScore (fun a => (wuEval ρ (u a)).re) (fun b => (wuEval ρ (v b)).re) ≤ wuBench (1/(d:ℝ)) := by
  obtain ⟨R,rfl⟩ := wuFactor ρ hρ
  have hR := hρ.2.1
  simp only [wuEval_sq, Complex.ofReal_re]
  rw [wuScore_eq hd (wuMass R hR hu) (wuMass R hR hv), wuBenchmark]
  apply sub_le_sub_left
  have hb := wuBound hu hv (by positivity) huv R hR
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_trans ?_ (div_le_div_of_nonneg_right hb (by positivity))
  field_simp
  exact le_rfl

noncomputable def wuPure (x : WuVec d) : WuMat d :=
  Matrix.of fun i j => x i * star (x j)

lemma wuPure_eval (x y : WuVec d) :
    wuEval (wuPure x) y = (Complex.normSq (wuIP x y) : ℂ) := by
  have h : star (wuIP x y) = wuIP y x := by simp [wuIP, star_sum, mul_comm]
  rw [← Complex.mul_conj, ← Complex.star_def, h, mul_comm]
  unfold wuIP
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [wuPure, Matrix.of_apply]
  ring

lemma wuPure_density (x : WuVec d) (hx : wuIP x x = 1) : wuDensity (wuPure x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [wuPure, mul_comm]
  · simpa [wuPure, wuIP, mul_comm] using hx
  · intro y
    rw [wuPure_eval, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

lemma wuAttain (hd : 0 < d) {u v : WuBasis d} (hu : wuON u)
    (huv : ∀ a b, Complex.normSq (wuIP (u a) (v b)) = 1/(d:ℝ)) (a : Fin d) :
    wuScore (fun i => (wuEval (wuPure (u a)) (u i)).re)
      (fun j => (wuEval (wuPure (u a)) (v j)).re) = wuBench (1/(d:ℝ)) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hp (i : Fin d) : (wuEval (wuPure (u a)) (u i)).re = if a = i then 1 else 0 := by
    rw [wuPure_eval, Complex.ofReal_re, hu]
    split <;> simp
  have hq (j : Fin d) : (wuEval (wuPure (u a)) (v j)).re = 1/(d:ℝ) := by
    rw [wuPure_eval, Complex.ofReal_re, huv]
  simp only [hp, hq]
  rw [wuScore_eq hd (by simp) (by simp [hd']), wuBenchmark]
  have h (i : Fin d) : wuF (if a = i then 1 else 0) (1/(d:ℝ)) =
      if a = i then wuF 1 (1/(d:ℝ)) else 0 := by
    split <;> simp [wuF, wuL]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro d hd
  dsimp only
  intro u v hu hv huv
  have hd' : 0 < d := by omega
  let a : Fin d := ⟨0, hd'⟩
  constructor
  · exact ⟨wuPure (u a), wuPure_density (u a) (by simpa [wuIP] using hu a a),
      wuAttain hd' (u := u) (v := v) hu huv a⟩
  · rintro _ ⟨ρ,hρ,rfl⟩
    exact wuUpper hd' (u := u) (v := v) hu hv huv (Matrix.of ρ) hρ
