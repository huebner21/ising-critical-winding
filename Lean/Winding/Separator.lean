import Winding.Shell
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy separator in finite volume

These lemmas verify the signed cut, the interpolation inequality and the
entropy calculation in the argument of Li, Mei and Xia. The optimized-cost
derivative formula, DSS, the field minimizer's variational inequality,
and the graph-specific variational and independence bounds are hypotheses.
-/

namespace Winding.Separator

open Winding.Shell Finset

variable {V E Ω : Type*}

/-- Adjacency after deleting bonds across the boundary of the positive set. -/
def retained (R : V → V → Prop) (m : V → ℝ) (x y : V) : Prop :=
  R x y ∧ (0 < m x ↔ 0 < m y)

def avoiding (R : V → V → Prop) (S : V → Prop) (x y : V) : Prop :=
  R x y ∧ ¬ S x ∧ ¬ S y

/-- No path survives between positive pins originally separated by S.
Here R is the original adjacency relation. -/
theorem cut_disconnects (R : V → V → Prop) (m : V → ℝ) (S : V → Prop)
    (hs : ∀ i, S i → m i ≤ 0) {x y : V} (hx : 0 < m x)
    (sep : ¬ Relation.ReflTransGen (avoiding R S) x y) :
    ¬ Relation.ReflTransGen (retained R m) x y := by
  intro path
  apply sep
  clear sep
  suffices 0 < m y ∧ Relation.ReflTransGen (avoiding R S) x y from this.2
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | @tail b c _ h ih =>
      have hc := h.2.mp ih.1
      exact ⟨hc, ih.2.tail ⟨h.1, fun hS => (hs b hS).not_gt ih.1,
        fun hS => (hs c hS).not_gt hc⟩⟩

lemma cut_sign {x y : ℝ} (h : ¬ (0 < x ↔ 0 < y)) : x * y ≤ 0 := by
  by_cases hx : 0 < x
  · have hy : y ≤ 0 := le_of_not_gt (fun hy => h (iff_of_true hx hy))
    exact mul_nonpos_of_nonneg_of_nonpos hx.le hy
  · have hy : 0 < y := by
      by_contra ht
      exact h (iff_of_false hx ht)
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hy.le

variable [Fintype E]

/-- At fixed means, turn on all deleted edges at once, from t=0 to t=1.
The envelope derivative is a weighted sum of free minus optimizing pairs.
DSS and the orientation of the cut force monotonicity on the full interval. -/
theorem cost_monotone (H : ℝ → ℝ) (J : E → ℝ) (m : V → ℝ) (x y : E → V)
    (free opt : ℝ → E → ℝ) (hj : ∀ e, 0 ≤ J e)
    (cut : ∀ e, ¬ (0 < m (x e) ↔ 0 < m (y e)))
    (dss : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e,
      opt t e - m (x e) * m (y e) ≤ free t e)
    (der : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H
      (∑ e, J e * (free t e - opt t e)) t) :
    H 0 ≤ H 1 := by
  have hm : MonotoneOn H (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    apply sum_nonneg
    intro e _
    apply mul_nonneg (hj e)
    linarith only [cut_sign (cut e), dss t (interior_subset ht) e]
  exact hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

variable [Fintype Ω]

/-- Relative entropy on the support of the jointly pinned event. -/
noncomputable def entropy (q p : Law Ω) : ℝ :=
  q.mean (fun ω => Real.log (q.mass ω / p.mass ω))

/-- The trial law is the negative field tilt on the pinned support. -/
theorem tilt_entropy (p q : Law Ω) (X : Ω → ℝ) {Z : ℝ}
    (hp : ∀ ω, 0 < p.mass ω) (hz : 0 < Z)
    (hq : ∀ ω, q.mass ω = p.mass ω * Real.exp (-X ω) / Z) :
    entropy q p = -q.mean X - Real.log Z := by
  have h (ω : Ω) : Real.log (q.mass ω / p.mass ω) = -1 * X ω - Real.log Z := by
    rw [hq, div_right_comm, mul_div_cancel_left₀ _ (hp ω).ne',
      Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]
    ring
  unfold entropy
  simp_rw [h]
  rw [Law.sub, Law.scale, Law.const]
  ring

variable {I : Type*} [Fintype I]

/-- First-order optimality over nonnegative fields says the tilted mean
vector pairs with every k≥0 to at most its pairing with h. -/
def Optimal (h μ : I → ℝ) : Prop :=
  ∀ k : I → ℝ, (∀ i, 0 ≤ k i) → ∑ i, k i * μ i ≤ ∑ i, h i * μ i

theorem complementary (h μ : I → ℝ) (hh : ∀ i, 0 ≤ h i) (ho : Optimal h μ) :
    (∑ i, h i * μ i) = 0 ∧ (∀ i, μ i ≤ 0) := by
  classical
  have hlo : 0 ≤ ∑ i, h i * μ i := by
    simpa using ho (fun _ => 0) (fun _ => le_rfl)
  have hhi := ho (fun i => 2 * h i) (fun i => mul_nonneg (by norm_num) (hh i))
  simp only [mul_assoc, ← mul_sum] at hhi
  have he : (∑ i, h i * μ i) = 0 := by linarith only [hlo, hhi]
  refine ⟨he, fun i => ?_⟩
  have hi := ho (fun j => if i = j then 1 else 0)
    (fun j => by dsimp only; split <;> norm_num)
  simpa [he] using hi

theorem optimizer_entropy (p q : Law Ω) (h : I → ℝ) (σ : I → Ω → ℝ) {Z : ℝ}
    (hp : ∀ ω, 0 < p.mass ω) (hz : 0 < Z)
    (hq : ∀ ω, q.mass ω = p.mass ω * Real.exp (-obs h σ ω) / Z)
    (hh : ∀ i, 0 ≤ h i) (ho : Optimal h (fun i => q.mean (σ i))) :
    entropy q p = -Real.log Z ∧ (∀ i, q.mean (σ i) ≤ 0) := by
  obtain ⟨he, hm⟩ := complementary _ _ hh ho
  refine ⟨?_, hm⟩
  rw [tilt_entropy p q _ hp hz hq]
  unfold obs
  rw [Law.sum_mean q (fun i ω => h i * σ i ω)]
  simp only [Law.scale, he]
  ring

/-- Entropy chain for the finite separator.

The shell is indexed by I through site. The numbers a,d,z are the two
plus probabilities and their joint probability, and a',d' refer to the
cut graph. H is the cost at the prescribed means as cut edges are
restored. The hypotheses trial and separated are the two variational
bounds at the endpoints. The latter is required only when the two pin
sets have no connecting path. The endpoint comparison a'≤a, d'≤d is
the Griffiths input. The right side uses the actual optimizer's tilt,
so the result also holds with the supremum of all tilt costs. -/
theorem pin_bound (p q : Law Ω) (h : I → ℝ) (σ : I → Ω → ℝ)
    (site : I → V) (m : V → ℝ) (A D : V → Prop) (R : V → V → Prop)
    (H : ℝ → ℝ) (J : E → ℝ) (x y : E → V) (free opt : ℝ → E → ℝ)
    {a d z a' d' : ℝ} (ha' : 0 < a') (hd' : 0 < d') (hjoint : 0 < z)
    (ga : a' ≤ a) (gd : d' ≤ d)
    (hp : ∀ ω, 0 < p.mass ω) (hh : ∀ i, 0 ≤ h i)
    (ho : Optimal h (fun i => q.mean (σ i)))
    (hq : ∀ ω, q.mass ω = p.mass ω * Real.exp (-obs h σ ω) /
      p.mean (fun u => Real.exp (-obs h σ u)))
    (hmean : ∀ i, m (site i) = q.mean (σ i))
    (pins : ∀ v, A v → 0 < m v)
    (sep : ∀ u v, A u → D v → ¬ Relation.ReflTransGen (avoiding R (Set.range site)) u v)
    (hj : ∀ e, 0 ≤ J e)
    (cut : ∀ e, ¬ (0 < m (x e) ↔ 0 < m (y e)))
    (dss : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e,
      opt t e - m (x e) * m (y e) ≤ free t e)
    (der : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H
      (∑ e, J e * (free t e - opt t e)) t)
    (trial : H 1 ≤ entropy q p - Real.log z)
    (separated : (∀ u v, A u → D v → ¬ Relation.ReflTransGen (retained R m) u v) →
       -Real.log a' - Real.log d' ≤ H 0) :
    Real.log (z / (a * d)) ≤ -Real.log (p.mean (fun u => Real.exp (-obs h σ u))) := by
  have hz : 0 < p.mean (fun u => Real.exp (-obs h σ u)) := by
    have hu : (univ : Finset Ω).Nonempty := by
      by_contra hn
      have ht := p.total
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at ht
      exact zero_ne_one ht
    exact sum_pos (fun u _ => mul_pos (hp u) (Real.exp_pos _)) hu
  obtain ⟨hen, hμ⟩ := optimizer_entropy p q h σ hp hz hq hh ho
  have hS : ∀ v, Set.range site v → m v ≤ 0 := by
    rintro v ⟨i, rfl⟩
    rw [hmean]
    exact hμ i
  have hcut := separated (fun u v hu hv =>
    cut_disconnects R m (Set.range site) hS (pins u hu) (sep u v hu hv))
  have hcost := cost_monotone H J m x y free opt hj cut dss der
  have ha := ha'.trans_le ga
  have hd := hd'.trans_le gd
  rw [Real.log_div hjoint.ne' (mul_pos ha hd).ne', Real.log_mul ha.ne' hd.ne']
  linarith only [Real.log_le_log ha' ga, Real.log_le_log hd' gd, trial, hcost, hcut, hen]

end Winding.Separator
