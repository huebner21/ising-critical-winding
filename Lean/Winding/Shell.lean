import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A common separator with small tilt cost

The finite space can be the joint spin configurations on all observed shells.
The input inequalities on its laws are explicit. In particular we do not
construct the infinite-volume laws, establish their correlation estimates,
or derive the separator inequality for the Ising model here.

We normalize by the mean absolute value. Choosing one hypothetical witness
to failure per shell avoids a separate compactness or attainment assumption.
-/

namespace Winding.Shell

open Finset

/-- A probability law on a finite sample space. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

variable {Ω : Type*} [Fintype Ω]

namespace Law

def mean (p : Law Ω) (X : Ω → ℝ) : ℝ := ∑ ω, p.mass ω * X ω

lemma mono (p : Law Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    p.mean X ≤ p.mean Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (p.nonneg ω)

lemma const (p : Law Ω) (a : ℝ) : p.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul, p.total, one_mul]

lemma sub (p : Law Ω) (X Y : Ω → ℝ) :
    p.mean (fun ω => X ω - Y ω) = p.mean X - p.mean Y := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma add (p : Law Ω) (X Y : Ω → ℝ) :
    p.mean (fun ω => X ω + Y ω) = p.mean X + p.mean Y := by
  simp only [mean, mul_add, sum_add_distrib]

lemma scale (p : Law Ω) (a : ℝ) (X : Ω → ℝ) :
    p.mean (fun ω => a * X ω) = a * p.mean X := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => mul_left_comm _ _ _

lemma ratio (p : Law Ω) (a : ℝ) (X : Ω → ℝ) :
    p.mean (fun ω => X ω / a) = p.mean X / a := by
  simp only [mean, div_eq_mul_inv, ← mul_assoc, sum_mul]

lemma sum_mean {ι : Type*} [Fintype ι] (p : Law Ω) (X : ι → Ω → ℝ) :
    p.mean (fun ω => ∑ i, X i ω) = ∑ i, p.mean (X i) := by
  simp only [mean, mul_sum]
  exact sum_comm

lemma sq_mean (p : Law Ω) (X : Ω → ℝ) :
    p.mean X ^ 2 ≤ p.mean (fun ω => X ω ^ 2) := by
  have h := p.mono (X := fun ω => 2 * p.mean X * X ω - p.mean X ^ 2)
    (Y := fun ω => X ω ^ 2) (fun ω => by nlinarith [sq_nonneg (X ω - p.mean X)])
  rw [sub, scale, const] at h
  nlinarith

lemma dominated_sq (p q : Law Ω) (X : Ω → ℝ) {B : ℝ}
    (h : ∀ ω, q.mass ω ≤ B * p.mass ω) :
    q.mean X ^ 2 ≤ B * p.mean (fun ω => X ω ^ 2) := by
  apply (q.sq_mean X).trans
  unfold mean
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ω) (sq_nonneg _)

/-- Cross terms of a finite family give the full second moment. -/
lemma sum_square {ι : Type*} [Fintype ι] (p : Law Ω) (X : ι → Ω → ℝ) :
    p.mean (fun ω => (∑ i, X i ω) ^ 2) =
      ∑ i, ∑ j, p.mean (fun ω => X i ω * X j ω) := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_mean p (fun i ω => ∑ j, X i ω * X j ω)]
  exact sum_congr rfl fun i _ => sum_mean p (fun j ω => X i ω * X j ω)

/-- The absolute moment used for normalization. -/
def M (p : Law Ω) (X : Ω → ℝ) : ℝ := p.mean (fun ω => |X ω|)

lemma M_nonneg (p : Law Ω) (X : Ω → ℝ) : 0 ≤ p.M X := by
  simpa only [const, M] using p.mono (X := fun _ => 0) (Y := fun ω => |X ω|)
    (fun ω => abs_nonneg _)

lemma M_control (p q : Law Ω) (X : Ω → ℝ) {B : ℝ}
    (h : ∀ ω, q.mass ω ≤ B * p.mass ω) : q.mean X ≤ B * p.M X := by
  apply (q.mono (Y := fun ω => |X ω|) (fun ω => le_abs_self _)).trans
  unfold M mean
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ω) (abs_nonneg _)

end Law

/-- A global supporting lower bound for the exponential, using the
quadratic Taylor inequality only on the negative part of the variable. -/
lemma support (x t : ℝ) :
    1 - x + t * (max x 0 - x) - t ^ 2 / 2 ≤ Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
    nlinarith [Real.one_sub_le_exp_neg x, sq_nonneg t]
  · rw [max_eq_right hx]
    nlinarith [Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hx), sq_nonneg (x + t)]

/-- The domination input only concerns the positive part of one observation.
The claim includes zero observations without taking a logarithm of zero. -/
theorem tilt_lower (p q : Law Ω) (X : Ω → ℝ) {b : ℝ}
    (h0 : 0 ≤ b) (hb : b ≤ 1 / 4)
    (hp : p.M X / 2 ≤ q.mean (fun ω => max (X ω) 0))
    (hm : q.mean X ≤ b * p.M X) :
    1 - 8 * b ^ 2 ≤ q.mean (fun ω => Real.exp (- X ω)) := by
  have h := q.mono (fun ω => support (X ω) (4 * b))
  rw [Law.sub, Law.add, Law.sub, Law.scale, Law.sub, Law.const, Law.const] at h
  have hu : p.M X / 4 ≤ q.mean (fun ω => max (X ω) 0) - q.mean X := by
    nlinarith [mul_le_mul_of_nonneg_right hb (p.M_nonneg X)]
  nlinarith [mul_le_mul_of_nonneg_left hu h0]

lemma tilt_log_of_lower {z b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ 1 / 4)
    (hz : 1 - 8 * b ^ 2 ≤ z) : -Real.log z ≤ 16 * b ^ 2 := by
  have hh : 1 / 2 ≤ z := by nlinarith
  have hpos : 0 < z := by linarith
  rw [← Real.log_inv]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg b)]

theorem tilt_cost (p q : Law Ω) (X : Ω → ℝ) {b : ℝ}
    (h0 : 0 ≤ b) (hb : b ≤ 1 / 4)
    (hp : p.M X / 2 ≤ q.mean (fun ω => max (X ω) 0))
    (hm : q.mean X ≤ b * p.M X) :
    -Real.log (q.mean (fun ω => Real.exp (- X ω))) ≤ 16 * b ^ 2 :=
  tilt_log_of_lower h0 hb (tilt_lower p q X h0 hb hp hm)

/-- A direct polynomial form of fourth-moment interpolation. -/
theorem moment_interpolation (p : Law Ω) (X : Ω → ℝ)
    (h4 : p.mean (fun ω => X ω ^ 4) ≤ 3 * p.mean (fun ω => X ω ^ 2) ^ 2) :
    p.mean (fun ω => X ω ^ 2) ≤ 3 * p.M X ^ 2 := by
  let V := p.mean (fun ω => X ω ^ 2)
  have hV : 0 ≤ V := (sq_nonneg _).trans (p.sq_mean X)
  let s := Real.sqrt (3 * V)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 3 * V := Real.sq_sqrt (by positivity)
  have hp := p.mono (X := fun ω => 3 * s ^ 2 * (X ω) ^ 2)
    (Y := fun ω => (X ω) ^ 4 + 2 * s ^ 3 * |X ω|) (fun ω => by
      have ht : 0 ≤ |X ω| * (|X ω| - s) ^ 2 * (|X ω| + 2 * s) := by positivity
      have hq : |X ω| ^ 4 = (X ω) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
      dsimp only
      rw [← hq, ← sq_abs (X ω)]
      linarith only [ht])
  rw [Law.scale, Law.add, Law.scale] at hp
  change 3 * s ^ 2 * V ≤ _ + 2 * s ^ 3 * p.M X at hp
  change _ ≤ 3 * V ^ 2 at h4
  rcases hs.eq_or_lt with hz | hpos
  · change V ≤ _
    nlinarith [sq_nonneg (p.M X)]
  have he : s ≤ 3 * p.M X := by
    apply le_of_mul_le_mul_left _ (pow_pos hpos 3)
    have hV' : V = s ^ 2 / 3 := by linarith
    rw [hV'] at hp h4
    linarith only [hp, h4]
  change V ≤ _
  nlinarith [sq_le_sq' (by linarith : -(3 * p.M X) ≤ s) he]

/-- Row kernel for shells indexed at successive ratios of eight. -/
noncomputable def kernel (i j : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((i - j) + (j - i))

private noncomputable def cumulative (i j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (i - j) + 2 - 2 * (1 / 2 : ℝ) ^ (j - i)

private lemma kernel_step (i j : ℕ) :
    kernel i j = cumulative i (j + 1) - cumulative i j := by
  unfold cumulative kernel
  by_cases h : j < i
  · rw [show j + 1 - i = 0 by omega, show j - i = 0 by omega, Nat.add_zero,
      show i - j = i - (j + 1) + 1 by omega, pow_succ]
    ring
  · rw [show i - (j + 1) = 0 by omega, show i - j = 0 by omega, zero_add,
      show j + 1 - i = j - i + 1 by omega, pow_succ]
    ring

lemma row_bound (i n : ℕ) : ∑ j : Fin n, kernel i j.val ≤ 3 := by
  rw [Fin.sum_univ_eq_sum_range (kernel i)]
  simp_rw [kernel_step]
  rw [sum_range_sub]
  unfold cumulative
  have ha : (1 / 2 : ℝ) ^ (i - n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : (1 / 2 : ℝ) ^ (0 - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc : 0 ≤ (1 / 2 : ℝ) ^ (n - i) := by positivity
  have hd : 0 ≤ (1 / 2 : ℝ) ^ (i - 0) := by positivity
  linarith

variable {n : ℕ}

/-- The full sum has second moment linear in the number of shells. -/
theorem gram_sum (p : Law Ω) (Y : Fin n → Ω → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (gram : ∀ i j, p.mean (fun ω => Y i ω * Y j ω) ≤ C * kernel i.val j.val) :
    p.mean (fun ω => (∑ i, Y i ω) ^ 2) ≤ n * (C * 3) := by
  rw [p.sum_square]
  calc
    _ ≤ ∑ _i : Fin n, C * 3 := by
      apply sum_le_sum
      intro i _
      apply (sum_le_sum (s := univ) (fun j _ => gram i j)).trans
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (row_bound i.val n) hc
    _ = _ := by simp

/-- Divide a shell observation by its mean absolute value. -/
noncomputable def normObs (p : Law Ω) (X : Ω → ℝ) (ω : Ω) : ℝ := X ω / p.M X

/-- The diagonal of the normalized Gram matrix is bounded assuming just
the fourth-moment bound. This includes degenerate observations. -/
theorem diagonal (p : Law Ω) (X : Ω → ℝ)
    (h4 : p.mean (fun ω => X ω ^ 4) ≤ 3 * p.mean (fun ω => X ω ^ 2) ^ 2) :
    p.mean (fun ω => normObs p X ω * normObs p X ω) ≤ 3 := by
  simp only [normObs, ← sq, div_pow]
  rw [Law.ratio]
  rcases (p.M_nonneg X).eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_iff₀ (pow_pos hp 2)).mpr (moment_interpolation p X h4)

/-- Uniform domination from conditional independence of the two pin
events given observations and positive association of the pin events.
Here a and d are their respective probabilities, z their joint
probability, and u and v their conditional probabilities. -/
theorem joint_density {a d z u v C : ℝ} (hz : 0 < z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ C * a) (hd : v ≤ C * d)
    (hassoc : a * d ≤ z) : u * v / z ≤ C ^ 2 := by
  apply (div_le_iff₀ hz).mpr
  calc
    _ ≤ (C * a) * (C * d) := mul_le_mul ha hd hv (hu.trans ha)
    _ = C ^ 2 * (a * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hassoc (sq_nonneg _)

/-- The shell is selected before the observation. The assumptions allow
a different family of observations on every shell, without any bound on
the number of possible weights. -/
theorem common_shell (p q : Law Ω) (A : Fin n → (Ω → ℝ) → Prop)
    {B C b : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hC : 3 ≤ C) (h0 : 0 ≤ b)
    (hsize : B * (C * 3) ≤ n * b ^ 2)
    (dom : ∀ ω, q.mass ω ≤ B * p.mass ω)
    (fourth : ∀ i X, A i X →
      p.mean (fun ω => X ω ^ 4) ≤ 3 * p.mean (fun ω => X ω ^ 2) ^ 2)
    (cross : ∀ i j, i ≠ j → ∀ X Y, A i X → A j Y →
      p.mean (fun ω => normObs p X ω * normObs p Y ω) ≤ C * kernel i.val j.val) :
    ∃ i, ∀ X, A i X → q.mean X ≤ b * p.M X := by
  classical
  by_contra hf
  push Not at hf
  choose X hX hbad using hf
  let Y : Fin n → Ω → ℝ := fun i => normObs p (X i)
  have gram : ∀ i j, p.mean (fun ω => Y i ω * Y j ω) ≤ C * kernel i.val j.val := by
    intro i j
    by_cases h : i = j
    · subst j
      simpa only [kernel, Nat.sub_self, Nat.add_zero, pow_zero, mul_one] using
        (diagonal p (X i) (fourth i (X i) (hX i))).trans hC
    · exact cross i j h (X i) (X j) (hX i) (hX j)
  have hmean (i : Fin n) : b < q.mean (Y i) := by
    have hm : 0 < p.M (X i) := by
      rcases (p.M_nonneg (X i)).eq_or_lt with hz | hp
      · have hk := (hbad i).trans_le (p.M_control q (X i) dom)
        rw [← hz, mul_zero, mul_zero] at hk
        exact (lt_irrefl _ hk).elim
      · exact hp
    change b < q.mean (fun ω => X i ω / p.M (X i))
    rw [Law.ratio]
    exact (lt_div_iff₀ hm).mpr (hbad i)
  have hsum : (n : ℝ) * b < q.mean (fun ω => ∑ i, Y i ω) := by
    rw [Law.sum_mean q Y]
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    simpa using sum_lt_sum_of_nonempty (s := univ) (f := fun _ => b)
      (g := fun i => q.mean (Y i)) hne (fun i _ => hmean i)
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hb' : 0 ≤ (n : ℝ) * b := mul_nonneg hn' h0
  have hlt : ((n : ℝ) * b) ^ 2 < q.mean (fun ω => ∑ i, Y i ω) ^ 2 :=
    sq_lt_sq' (by linarith) hsum
  apply lt_irrefl ((n : ℝ) * b ^ 2)
  apply lt_of_mul_lt_mul_left _ hn'
  calc
    (n : ℝ) * (n * b ^ 2) = ((n : ℝ) * b) ^ 2 := by ring
    _ < _ := hlt
    _ ≤ _ := p.dominated_sq q (fun ω => ∑ i, Y i ω) dom
    _ ≤ _ := mul_le_mul_of_nonneg_left (gram_sum p Y (by linarith) gram) hB
    _ = (n : ℝ) * (B * (C * 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize hn'

/-- The separator hypothesis is stated in upper-bound form. It holds
whenever the log pin cost is bounded by the supremum of the tilt costs
on each shell with a nonempty family of tests. -/
theorem pin_cost (p q : Law Ω) (A : Fin n → (Ω → ℝ) → Prop)
    {B C b R : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hC : 3 ≤ C)
    (h0 : 0 ≤ b) (hb : b ≤ 1 / 4) (hsize : B * (C * 3) ≤ n * b ^ 2)
    (dom : ∀ ω, q.mass ω ≤ B * p.mass ω)
    (fourth : ∀ i X, A i X →
      p.mean (fun ω => X ω ^ 4) ≤ 3 * p.mean (fun ω => X ω ^ 2) ^ 2)
    (cross : ∀ i j, i ≠ j → ∀ X Y, A i X → A j Y →
      p.mean (fun ω => normObs p X ω * normObs p Y ω) ≤ C * kernel i.val j.val)
    (posPart : ∀ i X, A i X → p.M X / 2 ≤ q.mean (fun ω => max (X ω) 0))
    (separator : ∀ i t, (∀ X, A i X →
      -Real.log (q.mean (fun ω => Real.exp (-X ω))) ≤ t) → R ≤ t) :
    R ≤ 16 * b ^ 2 := by
  obtain ⟨i, hi⟩ := common_shell p q A hn hB hC h0 hsize dom fourth cross
  exact separator i _ fun X hX => tilt_cost p q X h0 hb (posPart i X hX) (hi X hX)

/-- For the explicit choice of tilt size the pin cost is at most 48 B C / n.
B is a density bound, C bounds normalized off-diagonal correlations after
the dyadic kernel is removed, enlarged to at least 3. -/
theorem logarithmic_rate (p q : Law Ω) (A : Fin n → (Ω → ℝ) → Prop)
    {B C R : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hC : 3 ≤ C)
    (hsize : 192 * B * C ≤ n)
    (dom : ∀ ω, q.mass ω ≤ B * p.mass ω)
    (fourth : ∀ i X, A i X →
      p.mean (fun ω => X ω ^ 4) ≤ 3 * p.mean (fun ω => X ω ^ 2) ^ 2)
    (cross : ∀ i j, i ≠ j → ∀ X Y, A i X → A j Y →
      p.mean (fun ω => normObs p X ω * normObs p Y ω) ≤ C * kernel i.val j.val)
    (posPart : ∀ i X, A i X → p.M X / 2 ≤ q.mean (fun ω => max (X ω) 0))
    (separator : ∀ i t, (∀ X, A i X →
      -Real.log (q.mean (fun ω => Real.exp (-X ω))) ≤ t) → R ≤ t) :
    R ≤ 48 * B * C / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hC' : 0 ≤ C := by linarith
  let b := Real.sqrt (3 * B * C / n)
  have he : b ^ 2 = 3 * B * C / n := Real.sq_sqrt (by positivity)
  have hb : b ≤ 1 / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hn').mpr ?_⟩
    nlinarith
  have hsmall : B * (C * 3) ≤ (n : ℝ) * b ^ 2 := by
    rw [he, mul_div_cancel₀ _ hn'.ne']
    exact le_of_eq (by ring)
  apply (pin_cost p q A hn hB hC (Real.sqrt_nonneg _) hb hsmall
    dom fourth cross posPart separator).trans
  rw [he]
  exact le_of_eq (by ring)

/-- Write a,d for the two plus-event probabilities and z,w for the two
joint probabilities of ++ and +-. Spin flip symmetry gives the other
entries. The association hypothesis concerns monochromatic pin sets. -/
theorem wired_of_cost {a d z w : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hz : 0 < z) (hw : 0 ≤ w) (hassoc : 4 * a * d ≤ 2 * (z + w))
    (hcost : Real.log (z / (a * d)) ≤ 1 / 4) :
    (z - w) / (z + w) ≤ 1 / 2 := by
  have he : z / (a * d) ≤ Real.exp (1 / 4) :=
    (Real.log_le_iff_le_exp (by positivity)).mp hcost
  have hu : Real.exp (1 / 4) ≤ 3 / 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).trans
    norm_num
  have hk := (div_le_iff₀ (mul_pos ha hd)).mp (he.trans hu)
  apply (div_le_iff₀ (by positivity : 0 < z + w)).mpr
  linarith

/-- Finite-law conclusion for two separately wired terminals. Spatial
Markov, FKG, Lebowitz, correlation bounds and the entropy separator enter
as explicit hypotheses on the marginals, means and tests. -/
theorem wired (p q : Law Ω) (A : Fin n → (Ω → ℝ) → Prop)
    {B C a d z w : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hC : 3 ≤ C)
    (hsize : 192 * B * C ≤ n)
    (ha : 0 < a) (hd : 0 < d) (hz : 0 < z) (hw : 0 ≤ w)
    (hassoc : 4 * a * d ≤ 2 * (z + w))
    (dom : ∀ ω, q.mass ω ≤ B * p.mass ω)
    (fourth : ∀ i X, A i X →
      p.mean (fun ω => X ω ^ 4) ≤ 3 * p.mean (fun ω => X ω ^ 2) ^ 2)
    (cross : ∀ i j, i ≠ j → ∀ X Y, A i X → A j Y →
      p.mean (fun ω => normObs p X ω * normObs p Y ω) ≤ C * kernel i.val j.val)
    (posPart : ∀ i X, A i X → p.M X / 2 ≤ q.mean (fun ω => max (X ω) 0))
    (separator : ∀ i t, (∀ X, A i X →
      -Real.log (q.mean (fun ω => Real.exp (-X ω))) ≤ t) →
      Real.log (z / (a * d)) ≤ t) :
    (z - w) / (z + w) ≤ 1 / 2 := by
  apply wired_of_cost ha hd hz hw hassoc
  apply (logarithmic_rate p q A hn hB hC hsize dom fourth cross posPart separator).trans
  exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr (by linarith)

/-! ## From extreme assignments to arbitrary joint probabilities -/

/-- A positive two-spin table can be centered by row and column scaling.
The factors x and y multiply the first row and first column respectively. -/
theorem center_table {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a * x * y = d ∧ b * x = c * y := by
  let x := Real.sqrt (c * d / (a * b))
  have hx : 0 < x := by unfold x; positivity
  have he : x ^ 2 = c * d / (a * b) := Real.sq_sqrt (by positivity)
  have he' := (eq_div_iff (mul_pos ha hb).ne').mp he
  refine ⟨x, b * x / c, hx, by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, div_eq_iff hc.ne']
    linarith only [he']
  · rw [mul_div_cancel₀ _ hc.ne']

/-- If the centered table has correlation at most one half, its
unadjusted cross ratio is at most nine. Its correlation bound is a
separate physical input from the signed-field covariance theorem. -/
theorem centered_odds {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d)
    (corr : ∀ x y : ℝ, 0 < x → 0 < y → a * x * y = d → b * x = c * y →
      (d - b * x) / (d + b * x) ≤ 1 / 2) :
    a * d ≤ 9 * (b * c) := by
  obtain ⟨x, y, hx, hy, hx1, hx2⟩ := center_table ha hb hc hd
  have h := (div_le_iff₀ (by positivity : 0 < d + b * x)).mp (corr x y hx hy hx1 hx2)
  have hs : d ≤ 3 * (b * x) := by linarith
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  calc
    _ = (a * x * y) * d := by ring
    _ = d * d := by rw [hx1]
    _ ≤ (3 * (b * x)) * (3 * (b * x)) :=
      mul_le_mul hs hs hd.le (by positivity)
    _ = (3 * (b * x)) * (3 * (c * y)) := by rw [hx2]
    _ = _ := by ring

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [BoundedOrder α] [BoundedOrder β]

/-- The increasing-differences inequality of the log marginal supplied
by lattice FKG. The partial orders can be incomparable spin patterns. -/
def IncreasingDifferences (L : α → β → ℝ) : Prop :=
  ∀ a c b d, a ≤ c → b ≤ d → L a d + L c b ≤ L a b + L c d

lemma extreme_log (L : α → β → ℝ) (h : IncreasingDifferences L)
    {t : ℝ} (he : L ⊤ ⊤ + L ⊥ ⊥ ≤ t + L ⊤ ⊥ + L ⊥ ⊤)
    (a c : α) (b d : β) :
    L a b + L c d ≤ 2 * t + (L a d + L c b) := by
  have hrect (i : α) (j : β) :
      L i j + L ⊥ ⊥ ≤ t + L i ⊥ + L ⊥ j := by
    linarith only [he, h i ⊤ ⊥ j le_top bot_le, h ⊥ ⊤ j ⊤ bot_le le_top]
  linarith only [hrect a b, hrect c d, h ⊥ a ⊥ d bot_le bot_le, h ⊥ c ⊥ b bot_le bot_le]

/-- From the bound on opposite corners to a bound for any two
assignments on either set, even if they are incomparable. -/
theorem arbitrary_odds (P : α → β → ℝ) (hp : ∀ a b, 0 < P a b)
    (h : IncreasingDifferences (fun a b => Real.log (P a b)))
    (he : P ⊤ ⊤ * P ⊥ ⊥ ≤ 9 * (P ⊤ ⊥ * P ⊥ ⊤))
    (a c : α) (b d : β) :
    P a b * P c d ≤ 81 * (P a d * P c b) := by
  have ht := Real.log_le_log (mul_pos (hp _ _) (hp _ _)) he
  rw [Real.log_mul (hp _ _).ne' (hp _ _).ne',
    Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) (mul_pos (hp _ _) (hp _ _)).ne',
    Real.log_mul (hp _ _).ne' (hp _ _).ne'] at ht
  have hu := extreme_log (fun i j => Real.log (P i j)) h
    (t := Real.log 9) (by linarith only [ht]) a c b d
  apply (Real.log_le_log_iff (mul_pos (hp _ _) (hp _ _))
    (mul_pos (by norm_num : (0 : ℝ) < 81) (mul_pos (hp _ _) (hp _ _)))).mp
  rw [Real.log_mul (hp _ _).ne' (hp _ _).ne',
    Real.log_mul (by norm_num : (81 : ℝ) ≠ 0) (mul_pos (hp _ _) (hp _ _)).ne',
    Real.log_mul (hp _ _).ne' (hp _ _).ne', show (81 : ℝ) = 9 * 9 by norm_num,
    Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) (by norm_num : (9 : ℝ) ≠ 0)]
  linarith only [hu]

/-- Average the cross-ratio inequalities on a finite sample space.
Both inequalities have been multiplied through by their denominators. -/
theorem patch_comparison [Fintype α] [Fintype β] (P : α → β → ℝ)
    (hp : ∀ a b, 0 < P a b) (htotal : ∑ i, ∑ j, P i j = 1)
    (h : IncreasingDifferences (fun a b => Real.log (P a b)))
    (he : P ⊤ ⊤ * P ⊥ ⊥ ≤ 9 * (P ⊤ ⊥ * P ⊥ ⊤)) (a : α) (b : β) :
    (∑ j, P a j) * (∑ i, P i b) ≤ 81 * P a b ∧
    P a b ≤ 81 * ((∑ j, P a j) * (∑ i, P i b)) := by
  have prod : ∑ i, ∑ j, P a j * P i b = (∑ j, P a j) * (∑ i, P i b) := by
    simp only [← sum_mul, ← mul_sum]
  have joint : ∑ i, ∑ j, P a b * P i j = P a b := by
    simp only [← mul_sum, htotal, mul_one]
  constructor
  · calc
      _ = _ := prod.symm
      _ ≤ ∑ i, ∑ j, 81 * (P a b * P i j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => arbitrary_odds P hp h he a i j b
      _ = _ := by simp only [← mul_sum, htotal, mul_one]
  · calc
      _ = _ := joint.symm
      _ ≤ ∑ i, ∑ j, 81 * (P a j * P i b) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => arbitrary_odds P hp h he a i b j
      _ = _ := by
        rw [← prod]
        simp only [mul_sum]


/-- Product comparison once a bound holds on every conditional factor. -/
theorem product_step (u v : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ 81 * v i) : ∏ i, u i ≤ 81 ^ n * ∏ i, v i := by
  calc
    _ ≤ ∏ i, (81 * v i) := prod_le_prod (fun i _ => hu i) (fun i _ => huv i)
    _ = _ := by simp [prod_mul_distrib]

/-- Every table is conditional on the same earlier pieces of the prescribed
pattern, and records the next piece jointly with the distant assignment.
The two products are exactly the chain rules for the pattern before (r)
and after (s) conditioning on the distant assignment b. -/
theorem chain_comparison {I : Fin n → Type*} [∀ i, Fintype (I i)]
    [∀ i, PartialOrder (I i)] [∀ i, BoundedOrder (I i)] [Fintype β]
    (P : ∀ i, I i → β → ℝ) (hp : ∀ i a b, 0 < P i a b)
    (htotal : ∀ i, ∑ a, ∑ b, P i a b = 1)
    (h : ∀ i, IncreasingDifferences (fun a b => Real.log (P i a b)))
    (he : ∀ i, P i ⊤ ⊤ * P i ⊥ ⊥ ≤ 9 * (P i ⊤ ⊥ * P i ⊥ ⊤))
    (a : ∀ i, I i) (b : β) :
    let r := ∏ i, ∑ j, P i (a i) j
    let s := ∏ i, (P i (a i) b / ∑ x, P i x b)
    r ≤ 81 ^ n * s ∧ s ≤ 81 ^ n * r := by
  have hc (i : Fin n) : 0 < ∑ x, P i x b :=
    sum_pos (fun x _ => hp i x b) ⟨a i, mem_univ _⟩
  have hpos (i : Fin n) : 0 ≤ ∑ j, P i (a i) j :=
    sum_nonneg fun j _ => (hp i (a i) j).le
  have hm (i : Fin n) :=
    patch_comparison (P i) (hp i) (htotal i) (h i) (he i) (a i) b
  constructor
  · apply product_step _ _ hpos
    intro i
    rw [← mul_div_assoc, le_div_iff₀ (hc i)]
    exact (hm i).1
  · apply product_step _ _ (fun i => (div_pos (hp i (a i) b) (hc i)).le)
    intro i
    rw [div_le_iff₀ (hc i), mul_assoc]
    exact (hm i).2

/-! ## Pair estimates as sufficient hypotheses for the shell argument -/

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Linear spin observation with arbitrary weights. -/
def obs (w : I → ℝ) (σ : I → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * σ i ω

lemma obs_pair (p : Law Ω) (w : I → ℝ) (v : J → ℝ)
    (σ : I → Ω → ℝ) (τ : J → Ω → ℝ) :
    p.mean (fun ω => obs w σ ω * obs v τ ω) =
      ∑ i, ∑ j, (w i * v j) * p.mean (fun ω => σ i ω * τ j ω) := by
  simp only [obs, sum_mul]
  simp only [mul_sum]
  rw [Law.sum_mean p (fun i ω => ∑ j, w i * σ i ω * (v j * τ j ω))]
  apply sum_congr rfl
  intro i _
  rw [Law.sum_mean p (fun j ω => w i * σ i ω * (v j * τ j ω))]
  apply sum_congr rfl
  intro j _
  rw [← Law.scale]
  exact congrArg p.mean (funext fun ω => by ring)

/-- Use the fourth-moment inequality and a uniform lower bound on
the spin pairs to control the sum of nonnegative weights. -/
theorem patch_moment (p : Law Ω) (w : I → ℝ) (σ : I → Ω → ℝ) {a : ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (pairs : ∀ i j, 3 * a ^ 2 ≤ p.mean (fun ω => σ i ω * σ j ω))
    (h4 : p.mean (fun ω => obs w σ ω ^ 4) ≤ 3 * p.mean (fun ω => obs w σ ω ^ 2) ^ 2) :
    (∑ i, w i) * a ≤ p.M (obs w σ) := by
  have hh : 3 * ((∑ i, w i) * a) ^ 2 ≤ p.mean (fun ω => obs w σ ω ^ 2) := by
    calc
      _ = ((∑ i, w i) * (∑ j, w j)) * (3 * a ^ 2) := by ring
      _ ≤ _ := by
        simp only [sq (obs w σ _), obs_pair]
        rw [sum_mul, sum_mul]
        apply sum_le_sum
        intro i _
        rw [mul_sum, sum_mul]
        exact sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (pairs i j) (mul_nonneg (hw i) (hw j))
  nlinarith [moment_interpolation p (obs w σ) h4, p.M_nonneg (obs w σ)]

/-- The off-diagonal normalized bound follows from estimates on individual
spin pairs. Apply with K equal to the constant times the dyadic row kernel. -/
theorem normalized_cross (p : Law Ω) (w : I → ℝ) (v : J → ℝ)
    (σ : I → Ω → ℝ) (τ : J → Ω → ℝ) {a d K : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (mx : (∑ i, w i) * a ≤ p.M (obs w σ))
    (my : (∑ j, v j) * d ≤ p.M (obs v τ))
    (cross : ∀ i j, p.mean (fun ω => σ i ω * τ j ω) ≤ K * a * d) :
    p.mean (fun ω => normObs p (obs w σ) ω * normObs p (obs v τ) ω) ≤ K := by
  simp only [normObs, div_mul_div_comm]
  rw [Law.ratio]
  rcases (mul_nonneg (p.M_nonneg (obs w σ)) (p.M_nonneg (obs v τ))).eq_or_lt with hz | hp
  · simpa only [← hz, div_zero] using hK
  rw [div_le_iff₀ hp, obs_pair]
  calc
    _ ≤ ∑ i, ∑ j, (w i * v j) * (K * a * d) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (cross i j) (mul_nonneg (hw i) (hv j))
    _ = K * (((∑ i, w i) * a) * ((∑ j, v j) * d)) := by
      simp only [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left my (mul_nonneg (sum_nonneg fun i _ => hw i) ha)
        |>.trans (mul_le_mul_of_nonneg_right mx (p.M_nonneg _))) hK

/-- Patch mean bound from the conditional site means and the absolute
moment lower bound. This suffices at the fixed separation ratio. -/
theorem patch_bias (p q : Law Ω) (w : I → ℝ) (σ : I → Ω → ℝ) {a : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, q.mean (σ i) ≤ a / 4)
    (mx : (∑ i, w i) * a ≤ p.M (obs w σ)) :
    q.mean (obs w σ) ≤ (1 / 4) * p.M (obs w σ) := by
  unfold obs
  rw [Law.sum_mean q (fun i ω => w i * σ i ω)]
  calc
    _ ≤ ∑ i, w i * (a / 4) := by
      apply sum_le_sum
      intro i _
      rw [Law.scale]
      exact mul_le_mul_of_nonneg_left (hm i) (hw i)
    _ ≤ _ := by
      rw [← sum_mul]
      unfold obs at mx
      linarith only [mx]

/-- FKG for decreasing exponentials combines the negative-part estimates
on the individual patches. The resulting total tilt cost is at most the
number of patches, uniformly in the strength of the weights. -/
theorem patch_tilt_sum (p q : Law Ω) (X : I → Ω → ℝ)
    (hm : ∀ i, q.mean (X i) ≤ (1 / 4) * p.M (X i))
    (hp : ∀ i, p.M (X i) / 2 ≤ q.mean (fun ω => max (X i ω) 0))
    (fkg : ∏ i, q.mean (fun ω => Real.exp (-X i ω)) ≤
      q.mean (fun ω => Real.exp (-(∑ i, X i ω)))) :
    -Real.log (q.mean (fun ω => Real.exp (-(∑ i, X i ω)))) ≤ Fintype.card I := by
  let Z := fun i => q.mean (fun ω => Real.exp (-X i ω))
  have hz (i : I) : 0 < Z i := by
    have hu := tilt_lower p q (X i) (by norm_num) le_rfl (hp i) (hm i)
    exact lt_of_lt_of_le (by norm_num) hu
  have hs : -∑ i, Real.log (Z i) ≤ (Fintype.card I : ℝ) := by
    rw [← sum_neg_distrib]
    calc
      _ ≤ ∑ _i : I, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        exact (tilt_cost p q (X i) (by norm_num) le_rfl (hp i) (hm i)).trans (by norm_num)
      _ = _ := by simp
  have he := Real.log_le_log (prod_pos (s := univ) (fun i _ => hz i)) fkg
  rw [Real.log_prod (fun i _ => (hz i).ne')] at he
  exact (neg_le_neg he).trans hs

end Winding.Shell
