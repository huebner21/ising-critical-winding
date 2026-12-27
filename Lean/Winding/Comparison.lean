import Winding.Depth

/-!
Quantitative bridge to the labelled comparison. Lengths are normalized
by d. Write x = L/d, y = M/d, g = f_d d², so 0 ≤ x-y ≤ 1 and x ≥ 1.
The comparisons at the two periodic films, the deleted free rows and
the free corridor are stated separately. No log-cost asymptotics appear
in the hypotheses. -/
namespace Winding.Boundary
open Real
noncomputable section

/-- Only the lower side of the free film estimate is used, including the
regime y < 1 where positivity alone suffices. -/
theorem trimmed {x y g C F : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hr : x-y ≤ 1) (hg : 0 ≤ g) (hc : g ≤ C)
    (hf : 0 ≤ F) (hfilm : 1 ≤ y → g*y^2-C*y ≤ F) :
    g*x^2 - 3*C*x ≤ F := by
  have hh : 0 ≤ C := hg.trans hc
  have h0 : 0 ≤ x := by linarith
  have d1 : x^2-y^2 ≤ 2*x := by
    have := mul_le_mul_of_nonneg_right hr (add_nonneg h0 hy)
    nlinarith
  have d2 := mul_le_mul_of_nonneg_left d1 hg
  have d3 := mul_le_mul_of_nonneg_right hc h0
  by_cases h : 1 ≤ y
  · linarith [hfilm h,mul_le_mul_of_nonneg_left hyx hh]
  · have hh' : y^2 ≤ x := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh' hg]

variable {X Y : Type} [PartialOrder X] [BoundedOrder X]
  [PartialOrder Y] [BoundedOrder Y]

/-- Comparison data are in reduced free energy units. The free row terminal
weights are a for equal signs, b for unequal signs. -/
structure Geometry (S : Law X) (T : Law Y) (x y g C a b P R : ℝ) : Prop where
  size : 1 ≤ x
  core : 0 ≤ y
  sub : y ≤ x
  rim : x-y ≤ 1
  cost : 0 ≤ g
  coef : g ≤ C
  opposite : 0 < b
  aligned : b ≤ a
  film : 1 ≤ y → g*y^2 - C*y ≤ log (a/b)
  film₁ : P ≤ g*x^2+C*x
  film₂ : R ≤ g*(2*x)^2+C*(2*x)
  forced₁ : exp (-P) ≤ S.q ⊤
  forced₂ : exp (-R) ≤ T.q ⊤
  deleted₁ : S.q ⊤ ≤ b/a
  deleted₂ : T.q ⊤ ≤ (4*a*b/(2*(a^2+b^2)))^4
  -- Marginal comparisons with an unrestricted small cube.
  square : ∃ q, S.q ⊤ ≤ q ∧ q ≤ S.q ⊥ ∧ exp (-C) ≤ q ∧ exp (-C) ≤ 1-q
  corridor : exp (-(C*x)) ≤ 1 - T.q ⊥

variable {S : Law X} {T : Law Y} {x y g C a b P R : ℝ}

theorem Geometry.inputs (H : Geometry S T x y g C a b P R) :
    Inputs S T (g*x^2) (3*C*x) := by
  have hc := H.cost.trans H.coef
  have hx : 0 ≤ x := zero_le_one.trans H.size
  have hb := H.opposite
  have ha := hb.trans_le H.aligned
  have hF := log_nonneg ((one_le_div hb).mpr H.aligned)
  have hc' : C ≤ C*x := by simpa using mul_le_mul_of_nonneg_left H.size hc
  have hc'' : 0 ≤ C*x := mul_nonneg hc hx
  have trim := trimmed H.size H.core H.sub H.rim H.cost H.coef hF H.film
  have inv : b / a = exp (-log (a/b)) := by
    rw [exp_neg, exp_log (div_pos ha hb), inv_div]
  obtain ⟨q,h₁,h₂,h₃,h₄⟩ := H.square
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (exp_le_exp.mpr (by linarith [H.film₁])) H.forced₁
  · exact H.deleted₁.trans (inv.le.trans (exp_le_exp.mpr (by linarith)))
  · exact le_trans (exp_le_exp.mpr (by linarith [H.film₂])) H.forced₂
  · apply (H.deleted₂.trans (four_rows a b ha hb)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [inv, ← exp_nat_mul]
    norm_num
    linarith only [trim]
  · exact (exp_le_exp.mpr (by linarith : -(3*C*x) ≤ -C)).trans (h₃.trans h₂)
  · exact (exp_le_exp.mpr (by linarith : -(3*C*x) ≤ -C)).trans
      (h₄.trans (sub_le_sub_left h₁ _))
  · exact (exp_le_exp.mpr (by linarith : -(3*C*x) ≤ -(C*x))).trans H.corridor

theorem Geometry.costs (H : Geometry S T x y g C a b P R) :
    (∀ z, ratio S T worst ≤ ratio S T z) ∧
    |-log (ratio S T worst) - 8*(g*x^2)| ≤ 42*C*x + 2*log 16 ∧
    |-log (ratio S T allOpen) - 5*(g*x^2)| ≤ 42*C*x + 2*log 16 := by
  have H' := leading_costs S T H.inputs
  rw [show 42*C*x = 14*(3*C*x) by ring]
  exact ⟨minimum S T,H'⟩

end
end Winding.Boundary
