import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Labelled core comparison. The input is the conditional probability of
no odd winding for one small or large torus as a function of its core edges.
Different labelled tori can choose their restrictions independently. -/

namespace Winding.Boundary
noncomputable section
open Real

/-- The order on X is inclusion of the open core bonds. -/
structure Law (X : Type) [PartialOrder X] where
  q : X → ℝ
  pos : ∀ x, 0 < q x
  lt : ∀ x, q x < 1
  mono : Antitone q

variable {X Y : Type} [PartialOrder X] [BoundedOrder X]
  [PartialOrder Y] [BoundedOrder Y]

structure Labels (X Y : Type) where
  plus : Fin 2 → Y
  minus : Fin 2 → Y
  denPlus : Fin 3 → X
  denMinus : Fin 3 → X

variable (S : Law X) (T : Law Y)

def ratio (z : Labels X Y) : ℝ :=
  ((∏ i, T.q (z.plus i)) * ∏ i, (1 - T.q (z.minus i))) /
  ((∏ i, S.q (z.denPlus i)) * ∏ i, (1 - S.q (z.denMinus i)))

def worst : Labels X Y :=
  ⟨fun _ => ⊤, fun _ => ⊥, fun _ => ⊥, fun _ => ⊤⟩

def allOpen : Labels X Y :=
  ⟨fun _ => ⊤, fun _ => ⊤, fun _ => ⊤, fun _ => ⊤⟩

omit [BoundedOrder X] [BoundedOrder Y] in
theorem ratio_pos (z : Labels X Y) : 0 < ratio S T z := by
  apply div_pos <;> apply mul_pos <;> apply Finset.prod_pos <;> intro i _
  · exact T.pos _
  · exact sub_pos.mpr (T.lt _)
  · exact S.pos _
  · exact sub_pos.mpr (S.lt _)

/-- Choice of all ten extremizers using the order of the conditional laws. -/
theorem minimum (z : Labels X Y) : ratio S T worst ≤ ratio S T z := by
  unfold ratio worst
  refine div_le_div₀ ?_ ?_ ?_ ?_
  · exact mul_nonneg (Finset.prod_nonneg (fun _ _ => (T.pos _).le))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (T.lt _).le))
  · apply mul_le_mul
    · exact Finset.prod_le_prod (fun i _ => (T.pos _).le) (fun i _ => T.mono le_top)
    · exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (T.lt _).le)
        (fun i _ => sub_le_sub_left (T.mono bot_le) 1)
    · exact Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (T.lt _).le)
    · exact Finset.prod_nonneg (fun _ _ => (T.pos _).le)
  · exact mul_pos (Finset.prod_pos (fun _ _ => S.pos _))
      (Finset.prod_pos (fun _ _ => sub_pos.mpr (S.lt _)))
  · apply mul_le_mul
    · exact Finset.prod_le_prod (fun i _ => (S.pos _).le) (fun i _ => S.mono bot_le)
    · exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (S.lt _).le)
        (fun i _ => sub_le_sub_left (S.mono le_top) 1)
    · exact Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (S.lt _).le)
    · exact Finset.prod_nonneg (fun _ _ => (S.pos _).le)

theorem worst_value : ratio S T worst =
    (T.q ⊤ ^ 2 * (1 - T.q ⊥) ^ 2) / (S.q ⊥ ^ 3 * (1 - S.q ⊤) ^ 3) := by
  simp [ratio, worst]

theorem open_value : ratio S T allOpen =
    (T.q ⊤ ^ 2 * (1 - T.q ⊤) ^ 2) / (S.q ⊤ ^ 3 * (1 - S.q ⊤) ^ 3) := by
  simp [ratio, allOpen]

/-- Comparison for one row of two films with terminal weights a and b. -/
theorem row (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < 4*a*b / (2*(a^2 + b^2)) ∧ 4*a*b / (2*(a^2 + b^2)) ≤ 2*(b/a) := by
  constructor
  · positivity
  · field_simp
    nlinarith [mul_nonneg hb.le (sq_nonneg b)]

theorem four_rows (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (4*a*b / (2*(a^2+b^2)))^4 ≤ 16 * (b/a)^4 := by
  have H := row a b ha hb
  calc
    _ ≤ (2*(b/a))^4 := pow_le_pow_left₀ H.1.le H.2 4
    _ = _ := by ring

/-- A is the leading film term f_d L², E bounds the film and corridor errors.
The geometric and measure comparison hypotheses are explicit. -/
structure Inputs (S : Law X) (T : Law Y) (A E : ℝ) where
  err : 0 ≤ E
  lowerSmall : exp (-(A+E)) ≤ S.q ⊤
  upperSmall : S.q ⊤ ≤ exp (-(A-E))
  lowerLarge : exp (-(4*A+E)) ≤ T.q ⊤
  upperLarge : T.q ⊤ ≤ 16 * exp (-(4*(A-E)))
  cubeSmall : exp (-E) ≤ S.q ⊥
  cubeWind : exp (-E) ≤ 1 - S.q ⊤
  corridor : exp (-E) ≤ 1 - T.q ⊥

private theorem log_cost {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    -log ((a^2*b^2)/(c^3*d^3)) = -2 * log a - 2*log b + 3*log c + 3*log d := by
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  norm_num
  ring

theorem leading_costs {A E : ℝ} (h : Inputs S T A E) :
    |-log (ratio S T worst) - 8*A| ≤ 14*E + 2*log 16 ∧
    |-log (ratio S T allOpen) - 5*A| ≤ 14*E + 2*log 16 := by
  have ls := (log_le_log (exp_pos _) h.lowerSmall)
  have us := (log_le_log (S.pos _) h.upperSmall)
  have ll := (log_le_log (exp_pos _) h.lowerLarge)
  have ul := (log_le_log (T.pos _) h.upperLarge)
  rw [log_mul (by norm_num) (exp_pos _).ne'] at ul
  have ds := log_le_log (exp_pos _) h.cubeSmall
  have dw := log_le_log (exp_pos _) h.cubeWind
  have co := log_le_log (exp_pos _) h.corridor
  have to' := log_le_log (exp_pos _) (h.corridor.trans
    (sub_le_sub_left (T.mono (show (⊥ : Y) ≤ ⊤ from bot_le)) 1))
  simp only [log_exp] at ls us ll ul ds dw co to'
  have sn := log_nonpos (S.pos ⊥).le (S.lt ⊥).le
  have cn := log_nonpos (sub_pos.mpr (T.lt ⊥)).le (sub_le_self 1 (T.pos ⊥).le)
  have tn := log_nonpos (sub_pos.mpr (T.lt ⊤)).le (sub_le_self 1 (T.pos ⊤).le)
  have dn := log_nonpos (sub_pos.mpr (S.lt ⊤)).le (sub_le_self 1 (S.pos ⊤).le)
  have hp : 0 ≤ log 16 := log_nonneg (by norm_num)
  rw [worst_value, open_value, log_cost (T.pos _) (sub_pos.mpr (T.lt _)) (S.pos _)
      (sub_pos.mpr (S.lt _)), log_cost (T.pos _) (sub_pos.mpr (T.lt _)) (S.pos _)
      (sub_pos.mpr (S.lt _))]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h.err]

end
end Winding.Boundary
