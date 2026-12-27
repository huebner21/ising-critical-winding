import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
## Finite transfer estimates for critical winding

The inputs are a row kernel at time W with a two-sided comparison to its
marginal, the parity-resolved spectral data of a positive definite transfer
operator, and spectral coordinates of two projected block observables.
No dimension, trace bound, spectral gap bound, or power law is assumed.
The Ising construction and the proofs of the two physical estimates
(layer comparison and block correlation) remain in the paper.
-/

noncomputable section

open Finset
namespace Winding.Transfer

variable {S I : Type*} [Fintype S] [Fintype I]

/-- A rank-one minorant bounds every eigenvalue with a centered witness.
No reversibility is needed in this step. -/
theorem minorization (P : S → S → ℝ) (π f : S → ℝ) {a c : ℝ}
    (hrow : ∀ x, ∑ y, P x y = 1) (hmass : ∑ y, π y = 1)
    (hmin : ∀ x y, c * π y ≤ P x y)
    (hzero : ∑ y, π y * f y = 0)
    (hev : ∀ x, ∑ y, P x y * f y = a * f x)
    (hne : ∃ y, f y ≠ 0) : |a| ≤ 1 - c := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨x, _, hmax⟩ := univ.exists_max_image (fun y => |f y|) ⟨z, mem_univ z⟩
  have hx : 0 < |f x| := lt_of_lt_of_le (abs_pos.mpr hz) (hmax z (mem_univ z))
  have hsum : ∑ y, (P x y - c * π y) = 1 - c := by
    rw [sum_sub_distrib, hrow, ← mul_sum, hmass, mul_one]
  have hmain : ∑ y, (P x y - c * π y) * f y = a * f x := by
    simp_rw [sub_mul, mul_assoc c]
    rw [sum_sub_distrib, hev, ← mul_sum, hzero, mul_zero, sub_zero]
  apply le_of_mul_le_mul_right _ hx
  calc
    |a| * |f x| = |∑ y, (P x y - c * π y) * f y| := by rw [hmain, abs_mul]
    _ ≤ ∑ y, |(P x y - c * π y) * f y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (P x y - c * π y) * |f x| := by
      apply sum_le_sum
      intro y hy
      have hp := sub_nonneg.mpr (hmin x y)
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hmax y hy) hp
    _ = (1 - c) * |f x| := by rw [← sum_mul, hsum]

/-- The eigenvalues here are those for a single step. K is the W-step
kernel. The trace identity is required only at time W. The centered witness
is required for the leading odd mode only. -/
structure Data (S I : Type*) [Fintype S] [Fintype I] (W : ℕ) (c C : ℝ) where
  K : S → S → ℝ
  π : S → ℝ
  mass : ∑ y, π y = 1
  row : ∀ x, ∑ y, K x y = 1
  minor : ∀ x y, c * π y ≤ K x y
  major : ∀ x y, K x y ≤ C * π y
  val : I → ℝ
  pos : ∀ i, 0 < val i
  le_one : ∀ i, val i ≤ 1
  vacuum : ∃ i, val i = 1
  traceWidth : ∑ i, val i ^ W = ∑ x, K x x
  odd : Finset I
  lead : I
  mem : lead ∈ odd
  largest : ∀ i ∈ odd, val i ≤ val lead
  mode : ∃ f : S → ℝ, (∃ x, f x ≠ 0) ∧ (∑ y, π y * f y = 0) ∧
    ∀ x, ∑ y, K x y * f y = val lead ^ W * f x

variable {c C : ℝ} {W : ℕ} (d : Data S I W c C)

def radius := d.val d.lead

def gap := - Real.log (radius d)

def traceAt (n : ℕ) := ∑ i, d.val i ^ n

def oddTrace (n : ℕ) := ∑ i ∈ d.odd, d.val i ^ n

/-- The reversal trace, with all even contributions at sign +1. -/
def twisted (n : ℕ) : ℝ := by
  classical
  exact ∑ i, if i ∈ d.odd then -(d.val i ^ n) else d.val i ^ n

def noOdd (n : ℕ) := twisted d n / traceAt d n

theorem radius_pos : 0 < radius d := d.pos d.lead

theorem radius_le : radius d ≤ 1 := d.le_one d.lead

theorem width_contraction : radius d ^ W ≤ 1 - c := by
  obtain ⟨f, hne, hzero, hev⟩ := d.mode
  exact (le_abs_self _).trans (minorization d.K d.π f d.row d.mass d.minor hzero hev hne)

/-- Projected block sums, scaled by the standard deviations of the original
two observables. The remaining information is their correlation at time q. -/
structure Blocks (q : ℕ) (b : ℝ) where
  X : I → ℝ
  Y : I → ℝ
  unitX : ∑ i ∈ d.odd, X i ^ 2 ≤ 1
  unitY : ∑ i ∈ d.odd, Y i ^ 2 ≤ 1
  corr : b ≤ ∑ i ∈ d.odd, (X i * Y i) * d.val i ^ q

variable {q : ℕ} {b α : ℝ}

/-- The odd spectral expansion is bounded even when the summands change sign. -/
theorem block_bound (B : Blocks d q b) : b ≤ radius d ^ q := by
  have hp := pow_nonneg (radius_pos d).le q
  have hsum : ∑ i ∈ d.odd, (B.X i ^ 2 + B.Y i ^ 2) ≤ 2 := by
    rw [sum_add_distrib]
    linarith [B.unitX, B.unitY]
  have ht : 2 * b ≤ 2 * radius d ^ q := by
    calc
      2 * b ≤ 2 * (∑ i ∈ d.odd, B.X i * B.Y i * d.val i ^ q) :=
        mul_le_mul_of_nonneg_left B.corr (by norm_num)
      _ ≤ (∑ i ∈ d.odd, (B.X i ^ 2 + B.Y i ^ 2)) * radius d ^ q := by
        rw [mul_sum, sum_mul]
        apply sum_le_sum
        intro i hi
        have hxy : 2 * (B.X i * B.Y i) ≤ B.X i ^ 2 + B.Y i ^ 2 := by
          nlinarith [sq_nonneg (B.X i - B.Y i)]
        rw [← mul_assoc]
        exact mul_le_mul hxy (pow_le_pow_left₀ (d.pos i).le (d.largest i hi) q)
          (pow_nonneg (d.pos i).le q) (by positivity)
      _ ≤ 2 * radius d ^ q := mul_le_mul_of_nonneg_right hsum hp
  linarith

theorem gap_nonneg : 0 ≤ gap d :=
  neg_nonneg.mpr (Real.log_nonpos (radius_pos d).le (radius_le d))

/-- The two inequalities from a single layer comparison and one pair of
blocks separated by at least α times the width. -/
theorem gap_scale (B : Blocks d q b) (hb : 0 < b) (ha : 0 < α)
    (hq : α * W ≤ (q : ℝ)) :
    -Real.log (1 - c) ≤ gap d * W ∧ gap d * W ≤ -Real.log b / α := by
  have hl := Real.log_le_log (pow_pos (radius_pos d) W) (width_contraction d)
  have hu := Real.log_le_log hb (block_bound d B)
  rw [Real.log_pow] at hl hu
  constructor
  · unfold gap
    linarith
  · apply (le_div_iff₀ ha).mpr
    have hg := mul_le_mul_of_nonneg_right hq (gap_nonneg d)
    unfold gap at *
    linarith

theorem trace_ge (n : ℕ) : 1 ≤ traceAt d n := by
  obtain ⟨i, hi⟩ := d.vacuum
  have hs : d.val i ^ n ≤ traceAt d n :=
    single_le_sum (f := fun j => d.val j ^ n)
      (fun j _ => pow_nonneg (d.pos j).le n) (mem_univ i)
  rwa [hi, one_pow] at hs

theorem trace_le {n : ℕ} (hn : W ≤ n) : traceAt d n ≤ C := by
  calc
    traceAt d n ≤ traceAt d W := by
      apply sum_le_sum
      intro i _
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg (d.pos i).le W)
        (pow_le_one₀ (d.pos i).le (d.le_one i))
    _ = ∑ x, d.K x x := d.traceWidth
    _ ≤ ∑ x, C * d.π x := sum_le_sum fun x _ => d.major x x
    _ = C := by rw [← mul_sum, d.mass, mul_one]

theorem odd_ge (n : ℕ) : radius d ^ n ≤ oddTrace d n :=
  single_le_sum (f := fun j => d.val j ^ n)
    (fun j _ => pow_nonneg (d.pos j).le n) d.mem

/-- The shift by W avoids any factor depending on the dimension. -/
theorem odd_le {n : ℕ} (hn : W ≤ n) : oddTrace d n ≤ C * radius d ^ (n-W) := by
  calc
    oddTrace d n ≤ ∑ i ∈ d.odd, d.val i ^ W * radius d ^ (n-W) := by
      apply sum_le_sum
      intro i hi
      have he : d.val i ^ W * d.val i ^ (n-W) = d.val i ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hn]
      rw [← he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.pos i).le (d.largest i hi) _)
        (pow_nonneg (d.pos i).le W)
    _ = oddTrace d W * radius d ^ (n-W) := (sum_mul _ _ _).symm
    _ ≤ C * radius d ^ (n-W) := by
      have h : oddTrace d W ≤ traceAt d W :=
        sum_le_sum_of_subset_of_nonneg (subset_univ d.odd)
          (fun i _ _ => pow_nonneg (d.pos i).le W)
      exact mul_le_mul_of_nonneg_right (h.trans (trace_le d le_rfl))
        (pow_nonneg (radius_pos d).le _)

theorem twist_identity (n : ℕ) :
    twisted d n = traceAt d n - 2 * oddTrace d n := by
  classical
  have hide : oddTrace d n = ∑ i, if i ∈ d.odd then d.val i ^ n else 0 := by
    rw [← sum_filter]
    simp [oddTrace]
  unfold twisted traceAt
  rw [hide, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem winding_identity (n : ℕ) :
    1 - noOdd d n = 2 * oddTrace d n / traceAt d n := by
  have h : 0 < traceAt d n := lt_of_lt_of_le zero_lt_one (trace_ge d n)
  unfold noOdd
  rw [twist_identity]
  field_simp
  ring

theorem power_gap (n : ℕ) :
    radius d ^ n = Real.exp (-(n : ℝ) * gap d) := by
  unfold gap
  rw [neg_mul_neg, Real.exp_nat_mul, Real.exp_log (radius_pos d)]

theorem unshift {n : ℕ} (hn : W ≤ n) {U : ℝ} (hu : gap d * W ≤ U) :
    radius d ^ (n-W) ≤ Real.exp U * radius d ^ n := by
  rw [power_gap, power_gap, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hn]
  linarith

/-- Uniform winding bounds with no dependence on the number of row states.
The quantity Q in the article is the signed spectral ratio noOdd. -/
theorem long_cylinder (B : Blocks d q b) (hb : 0 < b) (ha : 0 < α)
    (hq : α * W ≤ (q : ℝ)) {n : ℕ} (hn : W ≤ n) :
    (2/C) * Real.exp (-(n : ℝ) * gap d) ≤ 1 - noOdd d n ∧
    1 - noOdd d n ≤ (2 * C * Real.exp (-Real.log b / α)) *
      Real.exp (-(n : ℝ) * gap d) := by
  have ht := trace_ge d n
  have ht' := trace_le d hn
  have hC : 0 < C := by linarith
  have ht0 : 0 < traceAt d n := by linarith
  have hr : 0 < radius d ^ n := pow_pos (radius_pos d) _
  have ho : 0 < oddTrace d n := hr.trans_le (odd_ge d n)
  rw [winding_identity, ← power_gap]
  constructor
  · calc
      (2/C) * radius d ^ n = 2 * radius d ^ n / C := by ring
      _ ≤ 2 * radius d ^ n / traceAt d n :=
        div_le_div_of_nonneg_left (by positivity) ht0 ht'
      _ ≤ 2 * oddTrace d n / traceAt d n :=
        div_le_div_of_nonneg_right (by linarith [odd_ge d n]) ht0.le
  · calc
      2 * oddTrace d n / traceAt d n ≤ 2 * oddTrace d n :=
        div_le_self (by positivity) ht
      _ ≤ 2 * (C * radius d ^ (n-W)) := by linarith [odd_le d hn]
      _ ≤ 2 * (C * (Real.exp (-Real.log b / α) * radius d ^ n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (unshift d hn (gap_scale d B hb ha hq).2) hC.le) (by norm_num)
      _ = 2 * C * Real.exp (-Real.log b / α) * radius d ^ n := by ring

/-- For positive minorization, the lower gap constant is strictly positive.
The width is positive, as needed to divide the bounds in gap_scale. -/
theorem gap_explicit (B : Blocks d q b) (hb : 0 < b) (ha : 0 < α)
    (hq : α * W ≤ (q : ℝ)) (hc : 0 < c) (hw : 0 < W) :
    0 < -Real.log (1 - c) ∧
    -Real.log (1 - c) / W ≤ gap d ∧ gap d ≤ (-Real.log b / α) / W := by
  have hw' : 0 < (W : ℝ) := by exact_mod_cast hw
  have h1 := (pow_pos (radius_pos d) W).trans_le (width_contraction d)
  have hg := gap_scale d B hb ha hq
  exact ⟨neg_pos.mpr (Real.log_neg h1 (by linarith)),
    (div_le_iff₀ hw').mpr hg.1, (le_div_iff₀ hw').mpr hg.2⟩


/-- The tube of square aspect ratio has a uniform positive winding probability. -/
theorem square_lower (B : Blocks d q b) (hb : 0 < b) (ha : 0 < α)
    (hq : α * W ≤ (q : ℝ)) :
    2 / C * Real.exp (Real.log b / α) ≤ 1 - noOdd d W := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one ((trace_ge d W).trans (trace_le d le_rfl))
  have hs : Real.log b / α ≤ -(W : ℝ) * gap d := by
    have hu := (gap_scale d B hb ha hq).2
    rw [neg_div] at hu
    linarith
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)).trans
    (long_cylinder d B hb ha hq le_rfl).1

/-- Wide aspect ratio. W is the longitudinal period and the width of
a single comparison tube, M is the full transverse side. The two physical
inputs are increasing-event comparison on the disjoint tubes and the
forced-complement comparison with the upper bound on the pinned film.
The floor operations count actual tubes and film bonds. -/
theorem wide_cylinder (B : Blocks d q b) (hb : 0 < b) (ha : 0 < α)
    (hq : α * W ≤ (q : ℝ)) {M : ℕ} (hw : 2 ≤ W) (hm : W ≤ M)
    (hprob : 0 ≤ noOdd d W) {F A Q : ℝ} (hA : 0 ≤ A)
    (hfilm : F ≤ A * ((M : ℝ) / ((W/2 : ℕ) : ℝ)) ^ 2)
    (hforced : Real.exp (-F) ≤ Q)
    (hpacked : Q ≤ (noOdd d W) ^ ((M/W)^2)) :
    Real.exp (-(9 * A) * ((M : ℝ) / W)^2) ≤ Q ∧
    Q ≤ Real.exp (-(2/C * Real.exp (Real.log b / α) / 4) * ((M : ℝ) / W)^2) := by
  let δ := 2 / C * Real.exp (Real.log b / α)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one ((trace_ge d W).trans (trace_le d le_rfl))
  have hd : 0 < δ := by unfold δ; positivity
  have hW : 0 < W := by omega
  have hW' : 0 < (W : ℝ) := by exact_mod_cast hW
  constructor
  · have hs : (0 : ℝ) < ((W/2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < W/2 by omega)
    have h3 : (W : ℝ) ≤ 3 * ((W/2 : ℕ) : ℝ) := by
      exact_mod_cast (show W ≤ 3 * (W/2) by omega)
    have hsize : (M : ℝ) / ((W/2 : ℕ) : ℝ) ≤ 3 * ((M : ℝ) / W) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hs hW']
      linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)]
    have hsquare := pow_le_pow_left₀ (by positivity) hsize 2
    apply le_trans _ hforced
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hsquare hA]
  · have ht : M ≤ 2 * (M/W) * W := by
      have h := Nat.div_add_mod M W
      have hl := Nat.mod_lt M hW
      have hp := Nat.div_pos hm hW
      nlinarith
    have hfrac : (M : ℝ) / W ≤ 2 * ((M/W : ℕ) : ℝ) := by
      rw [div_le_iff₀ hW']
      exact_mod_cast ht
    have hsquare := pow_le_pow_left₀ (by positivity) hfrac 2
    have hδ : δ ≤ 1 - noOdd d W := square_lower d B hb ha hq
    have hexp : noOdd d W ≤ Real.exp (-δ) := by
      linarith [Real.add_one_le_exp (-δ)]
    apply hpacked.trans
    apply (pow_le_pow_left₀ hprob hexp _).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow]
    change (((M/W : ℕ) : ℝ)) ^ 2 * -δ ≤ -(δ/4) * ((M : ℝ) / W)^2
    linarith [mul_le_mul_of_nonneg_left hsquare hd.le]


/-- A nonzero functional is nonzero on some principal upper-set indicator.
Take a maximal point of its support in the coordinate basis. -/
theorem monotone_test [PartialOrder S] (L : (S → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∃ f, L f ≠ 0) : ∃ f, Monotone f ∧ L f ≠ 0 := by
  classical
  let δ : S → S → ℝ := fun x y => if y = x then 1 else 0
  have hexp (f : S → ℝ) : ∑ x, f x • δ x = f := by
    funext y
    simp [sum_apply, δ]
  have hlin (f : S → ℝ) : L f = ∑ x, f x * L (δ x) := by
    calc
      L f = L (∑ x, f x • δ x) := by rw [hexp]
      _ = ∑ x, f x * L (δ x) := by simp [map_sum]
  let supp := univ.filter (fun x => L (δ x) ≠ 0)
  have hs : supp.Nonempty := by
    obtain ⟨f, hf⟩ := hL
    by_contra he
    apply hf
    rw [hlin]
    apply sum_eq_zero
    intro x hx
    by_cases hz : L (δ x) = 0
    · simp [hz]
    · exact (he ⟨x, mem_filter.mpr ⟨hx,hz⟩⟩).elim
  obtain ⟨x, hx⟩ := exists_maximal hs
  let F : S → ℝ := fun y => if x ≤ y then 1 else 0
  refine ⟨F, ?_, ?_⟩
  · intro y z hyz
    unfold F
    split_ifs with h h' <;> norm_num
    exact (h' (h.trans hyz)).elim
  · rw [hlin, sum_eq_single_of_mem x (mem_univ x)]
    · simpa [F] using (mem_filter.mp hx.1).2
    · intro y hy hyx
      by_cases hxy : x ≤ y
      · have hz : L (δ y) = 0 := by
          by_contra hn
          exact hyx (hx.eq_of_le (mem_filter.mpr ⟨hy, hn⟩) hxy).symm
        simp [hz]
      · simp [F, hxy]

/-- Spectral data off the constant mode. The functional L may be taken to
be the coefficient of any one top nonconstant basis vector. -/
structure Modes (S I : Type*) [Fintype I] [PartialOrder S]
    (T : Module.End ℝ (S → ℝ)) (a : ℝ) where
  aPos : 0 < a
  preserves : ∀ F, Monotone F → Monotone (T F)
  val : I → ℝ
  nonneg : ∀ i, 0 ≤ val i
  bounded : ∀ i, val i ≤ a
  e : I → S → ℝ
  eigen : ∀ i, T (e i) = val i • e i
  expand : ∀ f : S → ℝ, ∃ (m : ℝ) (u : I → ℝ), f = (fun _ => m) + ∑ i, u i • e i
  L : (S → ℝ) →ₗ[ℝ] ℝ
  nonzero : ∃ f, L f ≠ 0
  killsConst : ∀ m : ℝ, L (fun _ => m) = 0
  killsSmaller : ∀ i, val i < a → L (e i) = 0

open Filter Topology

/-- Power projection at the top nonconstant eigenvalue. The expansion
makes the limit elementary and handles arbitrary multiplicities. -/
theorem monotone_eigenfunction [PartialOrder S] [BoundedOrder S]
    {T : Module.End ℝ (S → ℝ)} {a : ℝ} (D : Modes S I T a) :
    ∃ g : S → ℝ, Monotone g ∧ (∃ x y, g x < g y) ∧ T g = a • g := by
  classical
  obtain ⟨f,hf,hL⟩ := monotone_test D.L D.nonzero
  obtain ⟨m,u,hu⟩ := D.expand f
  let F := ∑ i, u i • D.e i
  have hF : Monotone F := by
    intro x y hxy
    have hh := hf hxy
    rw [hu] at hh
    exact le_of_add_le_add_left hh
  have hLF : D.L F ≠ 0 := by
    rw [hu, map_add, D.killsConst, zero_add] at hL
    exact hL
  let z : I → ℝ := fun i => if D.val i = a then 1 else 0
  let g := ∑ i, (z i * u i) • D.e i
  have hg : T g = a • g := by
    unfold g
    rw [map_sum, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, D.eigen, smul_comm a]
    by_cases h : D.val i = a
    · rw [h]
    · simp [z, h]
  have hLg : D.L g ≠ 0 := by
    have heq : D.L g = D.L F := by
      unfold g F
      rw [map_sum, map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, map_smul]
      rcases (D.bounded i).eq_or_lt with he|hl
      · simp [z, he]
      · simp [D.killsSmaller i hl]
    rwa [heq]
  have hpow (i : I) (n : ℕ) : (T ^ n) (D.e i) = D.val i ^ n • D.e i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, D.eigen, smul_smul, pow_succ]
  let G := fun n : ℕ => fun x : S => (a ^ n)⁻¹ * (T ^ n) F x
  have hmono (n : ℕ) : Monotone (G n) := by
    have ht : Monotone ((T ^ n) F) := by
      induction n with
      | zero => simpa using hF
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact D.preserves _ ih
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (ht hxy) (inv_nonneg.mpr (pow_nonneg D.aPos.le n))
  have hlim (x : S) : Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
    have hterm (i : I) : Tendsto (fun n : ℕ => (D.val i / a)^n) atTop (𝓝 (z i)) := by
      rcases (D.bounded i).eq_or_lt with h|h
      · simp [h, z, D.aPos.ne']
      · unfold z
        rw [if_neg h.ne]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (D.nonneg i) D.aPos.le) ((div_lt_one D.aPos).mpr h)
    have hh : Tendsto
        (fun n : ℕ => ∑ i, ((D.val i / a)^n * u i) * D.e i x) atTop
        (𝓝 (∑ i, (z i * u i) * D.e i x)) :=
      tendsto_finset_sum _ (fun i _ => ((hterm i).mul_const (u i)).mul_const (D.e i x))
    unfold g
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    dsimp only [G, F]
    rw [map_sum, sum_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, hpow, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_pow]
    ring
  have hm : Monotone g := by
    intro x y hxy
    exact le_of_tendsto_of_tendsto (hlim x) (hlim y)
      (Eventually.of_forall (fun n => hmono n hxy))
  refine ⟨g, hm, ⟨⊥, ⊤, ?_⟩, hg⟩
  by_contra! h
  have he : g = fun _ => g ⊥ := by
    funext x
    exact le_antisymm ((hm le_top).trans h) (hm bot_le)
  apply hLg
  rw [he, D.killsConst]

omit [Fintype S] in
/-- The order argument at the end of the gap proof. If an increasing,
nonconstant eigenfunction has been obtained for the second eigenvalue,
its odd part is a nonzero eigenfunction at the same value. Obtaining the
increasing eigenfunction by powers of the operator is a separate input. -/
theorem odd_of_monotone [PartialOrder S] [BoundedOrder S]
    (T : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (flip : S → S)
    (hinv : Function.Involutive flip) (htop : flip ⊤ = ⊥)
    (hcomm : ∀ F, T (F ∘ flip) = T F ∘ flip)
    {f : S → ℝ} {a : ℝ} (hf : Monotone f) (hn : ∃ x y, f x < f y)
    (he : T f = a • f) :
    ∃ g : S → ℝ, g ≠ 0 ∧ (∀ x, g (flip x) = -g x) ∧ T g = a • g := by
  obtain ⟨x, y, hxy⟩ := hn
  have hbt : f ⊥ < f ⊤ := (hf bot_le).trans_lt (hxy.trans_le (hf le_top))
  refine ⟨f - f ∘ flip, ?_, ?_, ?_⟩
  · intro h
    have hz := congrFun h ⊤
    simp [htop] at hz
    linarith
  · intro x
    simp [hinv x]
  · rw [map_sub, hcomm, he, smul_sub]
    rfl

/-- The second eigenvalue occurs in the odd sector. -/
theorem highest_is_odd [PartialOrder S] [BoundedOrder S]
    {T : Module.End ℝ (S → ℝ)} {a : ℝ} (D : Modes S I T a)
    (flip : S → S) (hinv : Function.Involutive flip) (htop : flip ⊤ = ⊥)
    (hcomm : ∀ F, T (F ∘ flip) = T F ∘ flip) :
    ∃ g : S → ℝ, g ≠ 0 ∧ (∀ x, g (flip x) = -g x) ∧ T g = a • g := by
  obtain ⟨f, hf, hn, he⟩ := monotone_eigenfunction D
  exact odd_of_monotone T flip hinv htop hcomm hf hn he

end Winding.Transfer
