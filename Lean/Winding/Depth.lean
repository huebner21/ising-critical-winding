import Winding.Boundary
/-! Width thresholds. The variable x is L/(2w+1) and U is minus the log
of the labelled minimum. The squared width divided by length is equivalent
to w²/L for w ≥ 1. No monotonicity in the size index is needed. -/
namespace Winding.Boundary
open Real Filter
noncomputable section

/-- Absorb the perimeter correction into a quadratic cost with an additive
constant. This form is uniform even at bounded aspect ratios. -/
theorem absorb {A U x a b h : ℝ} (ha : 0 < a) (hx : 1 ≤ x) (hh : 0 ≤ h)
    (lo : a*x^2 ≤ A) (hi : A ≤ b*x^2)
    (err : |U-8*A| ≤ h*x) :
    4*a*x^2 ≤ U+h^2/(16*a) ∧ U ≤ (8*b+h)*x^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp err
  constructor
  · have aux : h*x ≤ 4*a*x^2 + h^2/(16*a) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (8*a*x - h)]
    linarith
  · have : h*x ≤ h*x^2 := mul_le_mul_of_nonneg_left (by nlinarith) hh
    linarith

variable {X Y : Type} [PartialOrder X] [BoundedOrder X]
  [PartialOrder Y] [BoundedOrder Y]

theorem quadratic_cost (S : Law X) (T : Law Y) {a b k x A E : ℝ}
    (hi : Inputs S T A E) (ha : 0 < a) (hx : 1 ≤ x) (hk : 0 ≤ k)
    (lo : a*x^2 ≤ A) (up : A ≤ b*x^2) (he : E ≤ k*x) :
    let h := 14*k+2*log 16
    let U := -log (ratio S T worst)
    4*a*x^2 ≤ U+h^2/(16*a) ∧ U ≤ (8*b+h)*x^2 := by
  have lp : 0 ≤ log 16 := log_nonneg (by norm_num)
  apply absorb ha hx (by positivity) lo up
  exact (leading_costs S T hi).1.trans (by nlinarith)

variable {U x L : ℕ → ℝ} {a b D : ℝ}

/-- Equivalence of uniform upper bounds on cost and on aspect. -/
theorem bounded_iff (ha : 0 < a) (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ x i) (lo : ∀ i, a*x i^2 ≤ U i+D) (up : ∀ i, U i ≤ b*x i^2) :
    (∃ M, ∀ i, U i ≤ M) ↔ ∃ M, ∀ i, x i ≤ M := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨1+(M+D)/a,fun i => ?_⟩
    have H : x i ^ 2 ≤ (M+D)/a := by rw [le_div_iff₀ ha]; linarith [lo i,hM i]
    nlinarith [sq_nonneg (x i - 1/2)]
  · rintro ⟨M,hM⟩
    exact ⟨b*M^2,fun i => (up i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i) (hM i) _) hb)⟩

/-- U/L → 0 iff L/(2w+1)² → 0, with x=L/(2w+1). -/
theorem sublinear_iff (ha : 0 < a) (hL : ∀ i, 0 < L i)
    (ht : Tendsto L atTop atTop)
    (lo : ∀ i, a*x i^2 ≤ U i+D) (up : ∀ i, U i ≤ b*x i^2) :
    Tendsto (fun i => U i/L i) atTop (nhds 0) ↔
    Tendsto (fun i => x i^2/L i) atTop (nhds 0) := by
  have vanish (r : ℝ) : Tendsto (fun i => r/L i) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht
  constructor
  · intro h
    have top := (h.add (vanish D)).div_const a
    simp only [add_zero,zero_div] at top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun i => div_nonneg (sq_nonneg _) (hL i).le) ?_
    intro i
    change x i ^ 2 / L i ≤ (U i/L i+D/L i)/a
    rw [le_div_iff₀ ha, ← add_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [lo i]) (hL i).le
  · intro h
    have top := h.const_mul b
    simp only [mul_zero] at top
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (vanish (-D)) top
    · intro i
      exact div_le_div_of_nonneg_right (by
        linarith [lo i,mul_nonneg ha.le (sq_nonneg (x i))]) (hL i).le
    · intro i
      change U i/L i ≤ b*(x i^2/L i)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (up i) (hL i).le

theorem depth_iff (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ w i)
    (ha : 0 < a) (hL : ∀ i, 0 < L i) (ht : Tendsto L atTop atTop)
    (lo : ∀ i, a*(L i/(2*w i+1))^2 ≤ U i+D)
    (up : ∀ i, U i ≤ b*(L i/(2*w i+1))^2) :
    Tendsto (fun i => U i/L i) atTop (nhds 0) ↔
    Tendsto (fun i => w i/√(L i)) atTop atTop := by
  rw [sublinear_iff (x:=fun i => L i/(2*w i+1)) ha hL ht lo up]
  have id (i : ℕ) : (L i / (2*w i+1))^2 / L i = L i / (2*w i+1)^2 := by
    have h := hL i
    have hw' : 0 < w i := by linarith [hw i]
    field_simp
  simp_rw [id]
  have hp (i : ℕ) : 0 < 2*w i+1 := by linarith [hw i]
  constructor
  · intro h
    have hs := h.sqrt
    rw [sqrt_zero] at hs
    have hst : Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
    have hr : Tendsto (fun i => √(L i/(2*w i+1)^2)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs,
        (Eventually.of_forall fun i => sqrt_pos.mpr (div_pos (hL i) (pow_pos (hp i) _)))⟩
    have HH := (hst.comp hr).atTop_div_const (by norm_num : (0:ℝ) < 3)
    refine tendsto_atTop_mono (fun i => ?_) HH
    change (√(L i / (2*w i+1)^2))⁻¹ / 3 ≤ w i / √(L i)
    rw [sqrt_div (hL i).le,sqrt_sq (hp i).le,inv_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith [hw i]) (sqrt_nonneg _)
  · intro h
    have h' := (h.inv_tendsto_atTop).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun i => div_nonneg (hL i).le (sq_nonneg _)) ?_
    intro i
    change L i / (2*w i+1)^2 ≤ ((w i / √(L i))⁻¹)^2
    rw [inv_div,div_pow,sq_sqrt (hL i).le]
    exact div_le_div_of_nonneg_left (hL i).le (pow_pos (by linarith [hw i]) _)
      (by nlinarith [hw i])

end
end Winding.Boundary
