import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Critical film estimates

Finite weighted block sums give a lower bound on the terminal cost. A separate
argument identifies the limiting free energy per unit area and the uniform
boundary error. All geometry and Ising-specific inputs are hypotheses.
-/

open Filter Topology
namespace Winding.Film
noncomputable section

section Blocks
variable {Ω : Type*} [Fintype Ω]

/-- Finite weighted expectation. The inequalities below are homogeneous. -/
def avg (p X : Ω → ℝ) : ℝ := ∑ i, p i * X i

theorem weightedCS {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (X Y : Ω → ℝ) :
    avg p (fun i ↦ X i * Y i) ^ 2 ≤
      avg p (fun i ↦ X i ^ 2) * avg p (fun i ↦ Y i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ Real.sqrt (p i) * X i) (fun i ↦ Real.sqrt (p i) * Y i)
  have he (i : Ω) : Real.sqrt (p i) * X i * (Real.sqrt (p i) * Y i)
      = p i * (X i * Y i) := by
    calc
      _ = Real.sqrt (p i) ^ 2 * (X i * Y i) := by ring
      _ = _ := by rw [Real.sq_sqrt (hp i)]
  simpa only [avg, he, mul_pow, Real.sq_sqrt (hp _)] using h

/-- An FK connection bound. The hypotheses on the mixed moment encode
independent cluster coloring, Lebowitz's inequality and the given block
correlation. The indicator can be any idempotent real-valued function. -/
theorem contact_lower {p U V H : Ω → ℝ} {c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hH : ∀ i, H i ^ 2 = H i)
    (huv : 0 < avg p (fun i ↦ U i ^ 2) * avg p (fun i ↦ V i ^ 2))
    (hcolor : avg p (fun i ↦ U i * V i) =
      avg p (fun i ↦ U i * V i * H i))
    (hfour : avg p (fun i ↦ (U i * V i) ^ 2) ≤
      avg p (fun i ↦ U i ^ 2) * avg p (fun i ↦ V i ^ 2) +
      2 * avg p (fun i ↦ U i * V i) ^ 2)
    (hcorr : c ^ 2 * (avg p (fun i ↦ U i ^ 2) * avg p (fun i ↦ V i ^ 2)) ≤
      avg p (fun i ↦ U i * V i) ^ 2) :
    c ^ 2 / 3 ≤ avg p H := by
  have hprob : 0 ≤ avg p H := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hp i) ((hH i) ▸ sq_nonneg (H i))
  have hs := weightedCS hp (fun i ↦ U i * V i) H
  simp only [hH, ← hcolor] at hs
  have ht := weightedCS hp U V
  have hw : avg p (fun i ↦ (U i * V i) ^ 2) ≤
      3 * (avg p (fun i ↦ U i ^ 2) * avg p (fun i ↦ V i ^ 2)) := by
    linarith
  have h := hcorr.trans (hs.trans (mul_le_mul_of_nonneg_right hw hprob))
  apply le_of_mul_le_mul_right _ huv
  linarith

end Blocks


/-- The factor 2 in the conversion from terminal correlation to film cost. -/
theorem terminal_cost {A D r : ℝ} (hD : 0 < D) (hAD : D ≤ A)
    (ht : r ≤ (A - D) / (A + D)) :
    2 * r ≤ Real.log (A / D) := by
  let f (x : ℝ) := Real.log x - 2 * ((x - 1) / (x + 1))
  let g (x : ℝ) := x⁻¹ - 2 * ((1 * (x + 1) - (x - 1) * 1) / (x + 1) ^ 2)
  have hf (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) : HasDerivAt f (g x) x := by
    have h : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact (Real.hasDerivAt_log h.ne').sub
      ((((hasDerivAt_id' x).sub_const 1).div ((hasDerivAt_id' x).add_const 1)
        (show x + 1 ≠ 0 by positivity)).const_mul 2)
  have hg (x : ℝ) (hx : x ∈ interior (Set.Ici (1 : ℝ))) : 0 ≤ g x := by
    have h : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx : x ∈ Set.Ici (1 : ℝ))
    unfold g
    field_simp
    nlinarith [sq_nonneg (x - 1)]
  have hm : MonotoneOn f (Set.Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hg
  have ha : 1 ≤ A / D := (le_div_iff₀ hD).mpr (by simpa)
  have h := hm (Set.self_mem_Ici) ha ha
  have h0 : f 1 = 0 := by simp [f]
  have h1 : (A / D - 1) / (A / D + 1) = (A - D) / (A + D) := by
    have hA := hD.trans_le hAD
    field_simp
  rw [h0] at h
  unfold f at h
  rw [h1] at h
  linarith


section Patch

variable {Ω : Type*} [Fintype Ω]

/-- Two mixtures of the same conditional patch law may have different
weights because the external spins have different distributions. -/
theorem mixture_upper {p t q : Ω → ℝ} {M : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, p i = 1) (hu : ∑ i, t i = 1)
    (h : ∀ i j, q i ≤ M * q j) :
    avg p q ≤ M * avg t q := by
  have hx (j : Ω) : avg p q ≤ M * q j := by
    calc
      _ ≤ ∑ i, p i * (M * q j) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i j) (hp i)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  calc
    _ = ∑ j, t j * avg p q := by rw [← Finset.sum_mul, hu, one_mul]
    _ ≤ ∑ j, t j * (M * q j) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (ht j)
    _ = _ := by
      rw [avg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A common lifted neighborhood with a uniform conditional log-odds
bound controls one step of an arbitrary comparison of larger domains.
The functions p and t encode the two shell laws given all earlier pins. -/
theorem patch_step {p t q : Ω → ℝ} {M x y : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, p i = 1) (hu : ∑ i, t i = 1)
    (h : ∀ i j, q i ≤ Real.exp M * q j)
    (hx : 0 < x) (hy : 0 < y)
    (hex : x = avg p q) (hey : y = avg t q) :
    |Real.log x - Real.log y| ≤ M := by
  rw [abs_sub_le_iff, ← Real.log_div hx.ne' hy.ne', ← Real.log_div hy.ne' hx.ne',
    Real.log_le_iff_le_exp (div_pos hx hy), Real.log_le_iff_le_exp (div_pos hy hx),
    div_le_iff₀ hy, div_le_iff₀ hx, hex, hey]
  exact ⟨mixture_upper hp ht hs hu h, mixture_upper ht hp hu hs h⟩

/-- Accumulated log-likelihood cost across a succession of patches.
The two probability paths encode the same ordered pins, with different
surroundings. Orientation of the two terminal signs may be swapped. -/
theorem patch_telescope {x y : ℕ → ℝ} {M : ℝ} {n : ℕ}
    (hx : ∀ i ≤ n, 0 < x i) (hy : ∀ i ≤ n, 0 < y i)
    (hstep : ∀ i < n,
      |Real.log (x (i+1) / x i) - Real.log (y (i+1) / y i)| ≤ M) :
    |Real.log (x n / y n) - Real.log (x 0 / y 0)| ≤ n * M := by
  let f (i : ℕ) := Real.log (x i / y i)
  have he (i : ℕ) (hi : i < n) : |f (i+1) - f i| ≤ M := by
    have h := hstep i hi
    have hi' : i + 1 ≤ n := hi
    unfold f
    rw [Real.log_div (hx _ hi').ne' (hy _ hi').ne',
      Real.log_div (hx _ hi.le).ne' (hy _ hi.le).ne']
    rw [Real.log_div (hx _ hi').ne' (hx _ hi.le).ne',
      Real.log_div (hy _ hi').ne' (hy _ hi.le).ne'] at h
    convert h using 2
    ring
  change |f n - f 0| ≤ _
  rw [← Finset.sum_range_sub f n]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range n, M :=
      Finset.sum_le_sum fun i hi ↦ he i (Finset.mem_range.mp hi)
    _ = _ := by simp

end Patch


/-- Summing log-probability costs over dyadic bands incurs a uniform
factor two. The area and patch estimates for each band are inputs. -/
theorem dyadic_cost {x : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (hx : ∀ i < n, |x i| ≤ M * (1/2 : ℝ) ^ i) :
    |∑ i ∈ Finset.range n, x i| ≤ 2 * M := by
  have hn (k : ℕ) :
      ∑ i ∈ Finset.range k, M * (1/2 : ℝ) ^ i = 2 * M * (1 - (1/2 : ℝ) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, M * (1/2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i hi ↦ hx i (Finset.mem_range.mp hi)
    _ ≤ 2 * M := by
      rw [hn]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- The two strips and the two retained patterns contribute additively to
the log-ratio discrepancy between a cut and an uncut domain. -/
theorem band_comparison {A B A₀ B₀ M : ℝ} {p q : ℕ → ℝ} {n : ℕ}
    (hM : 0 ≤ M) (ha : |A - A₀| ≤ M) (hb : |B - B₀| ≤ M)
    (hp : ∀ i < n, |p i| ≤ M * (1/2 : ℝ) ^ i)
    (hq : ∀ i < n, |q i| ≤ M * (1/2 : ℝ) ^ i)
    (h : A₀ - B₀ = (∑ i ∈ Finset.range n, p i) - ∑ i ∈ Finset.range n, q i) :
    |A - B| ≤ 6 * M := by
  have h₀ : |A₀ - B₀| ≤ 2*M + 2*M := by
    rw [h]
    exact (abs_sub _ _).trans (add_le_add (dyadic_cost hM n hp) (dyadic_cost hM n hq))
  rw [abs_sub_comm] at hb
  linarith [abs_sub_le A A₀ B, abs_sub_le A₀ B₀ B]


/-- Local comparison data for one pair of conditional patch probabilities.
All shell configurations are indexed by a finite type of variable size. -/
def Local (x y M : ℝ) : Prop :=
  ∃ (k : ℕ) (p t q : Fin k → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ t i) ∧ (∑ i, p i) = 1 ∧ (∑ i, t i) = 1 ∧
    (∀ i j, q i ≤ Real.exp M * q j) ∧ x = avg p q ∧ y = avg t q

/-- A comparison of two probability paths by n successive patches. -/
def PathCost (z T : ℝ) : Prop :=
  ∃ (n : ℕ) (x y : ℕ → ℝ) (M : ℝ), (n : ℝ) * M ≤ T ∧
    (∀ i ≤ n, 0 < x i) ∧ (∀ i ≤ n, 0 < y i) ∧
    (∀ i < n, Local (x (i+1) / x i) (y (i+1) / y i) M) ∧
    z = Real.log (x n / y n) - Real.log (x 0 / y 0)

/-- Multiple paths allow for different faces and different tiles. -/
def Paths (z T : ℝ) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ℝ),
    z = ∑ i, a i ∧ (∑ i, b i) ≤ T ∧ ∀ i, PathCost (a i) (b i)

theorem Paths.bound {z T : ℝ} (h : Paths z T) : |z| ≤ T := by
  obtain ⟨k, a, b, rfl, hsum, hw⟩ := h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hsum)
  intro i _
  obtain ⟨n, x, y, M, hc, hx, hy, hstep, he⟩ := hw i
  rw [he]
  refine (patch_telescope hx hy ?_).trans hc
  intro j hj
  obtain ⟨k, p, t, q, hp, ht, hs, hu, hab, hex, hey⟩ := hstep j hj
  exact patch_step hp ht hs hu hab (div_pos (hx _ hj) (hx j hj.le))
    (div_pos (hy _ hj) (hy j hj.le)) hex hey

/-- A geometric certificate consists of the rim paths, the paths in each
retained band for both terminal assignments and the cost identity. The
existence of this decomposition for films is supplied by the lattice proof. -/
def Cover (A B M : ℝ) : Prop :=
  ∃ (A₀ B₀ : ℝ) (p q : ℕ → ℝ) (n : ℕ),
    Paths (A - A₀) M ∧ Paths (B - B₀) M ∧
    (∀ i < n, Paths (p i) (M * (1/2 : ℝ)^i)) ∧
    (∀ i < n, Paths (q i) (M * (1/2 : ℝ)^i)) ∧
    A₀ - B₀ = (∑ i ∈ Finset.range n, p i) - ∑ i ∈ Finset.range n, q i

theorem Cover.bound {A B M : ℝ} (hM : 0 ≤ M) (h : Cover A B M) :
    |A - B| ≤ 6 * M := by
  obtain ⟨A₀, B₀, p, q, n, ha, hb, hp, hq, he⟩ := h
  exact band_comparison hM ha.bound hb.bound
    (fun i hi ↦ (hp i hi).bound) (fun i hi ↦ (hq i hi).bound) he


/-- Width is measured in sites and thickness in bonds. -/
def density (F : ℕ → ℝ) (W : ℕ) := F W / (W : ℝ) ^ 2

def values (F : ℕ → ℝ) (d : ℕ) : Set ℝ :=
  {z | ∃ W : ℕ, d ≤ W ∧ density F W = z}

/-- This definition only takes a supremum. Convergence is proved below. -/
def coefficient (F : ℕ → ℝ) (d : ℕ) : ℝ := sSup (values F d)

/-- Physical inputs at a fixed thickness d. Here F is the free-side film.
The lower bound from a single pair of correlated blocks is used separately.
Uniform rim control is required only when the width is at least 8d. -/
structure Estimates (F : ℕ → ℝ) (d : ℕ) (C R : ℝ) : Prop where
  thick : 0 < d
  area : 0 ≤ C
  rim : 0 ≤ R
  cost : ∀ W, d ≤ W → 0 ≤ F W
  upper : ∀ W, d ≤ W → F W ≤ C * ((W : ℝ) / d) ^ 2
  tile : ∀ W k : ℕ, d ≤ W → 0 < k → (k : ℝ) ^ 2 * F W ≤ F (k*W)
  cut : ∀ W k : ℕ, 8*d ≤ W → 0 < k →
    |F (k*W) - (k : ℝ)^2 * F W| ≤ (k : ℝ)^2 * (R * W / d)

/-- Assumptions on the periodic film G. Periods of size one or two
are deliberately unconstrained. -/
structure Periodic (F G : ℕ → ℝ) (d : ℕ) (C R : ℝ) : Prop where
  cost : ∀ W, d ≤ W → 3 ≤ W → 0 ≤ G W
  upper : ∀ W, d ≤ W → 3 ≤ W → G W ≤ C * ((W : ℝ) / d) ^ 2
  cut : ∀ W, 8*d ≤ W → 3 ≤ W → |G W - F W| ≤ R * W / d

namespace Estimates
variable {F G : ℕ → ℝ} {d : ℕ} {C R : ℝ}

theorem values_nonempty (F : ℕ → ℝ) (d : ℕ) : (values F d).Nonempty :=
  ⟨density F d, d, le_rfl, rfl⟩

theorem on_values (h : Estimates F d C R) {v : ℝ} (hv : v ∈ values F d) :
    v ≤ C / (d : ℝ)^2 := by
  obtain ⟨W, hw, rfl⟩ := hv
  have hw' : 0 < W := h.thick.trans_le hw
  apply (div_le_iff₀ (by positivity : 0 < (W : ℝ)^2)).mpr
  calc
    _ ≤ C * ((W : ℝ) / d) ^ 2 := h.upper W hw
    _ = _ := by rw [div_pow]; ring

theorem values_bounded (h : Estimates F d C R) : BddAbove (values F d) :=
  ⟨C / (d : ℝ)^2, fun _ hv ↦ h.on_values hv⟩

theorem density_le (h : Estimates F d C R) {W : ℕ} (hw : d ≤ W) :
    density F W ≤ coefficient F d :=
  le_csSup h.values_bounded ⟨W, hw, rfl⟩

theorem coefficient_nonneg (h : Estimates F d C R) : 0 ≤ coefficient F d :=
  (div_nonneg (h.cost d le_rfl) (sq_nonneg _)).trans (h.density_le le_rfl)

theorem coefficient_upper (h : Estimates F d C R) :
    coefficient F d ≤ C / (d : ℝ)^2 :=
  csSup_le (values_nonempty F d) fun _ hv ↦ h.on_values hv

/-- A single positive cost a at a width at most B*d propagates to all
large widths with coefficient at least (a/B²)/d². -/
theorem coefficient_lower (h : Estimates F d C R) {W : ℕ} {B a : ℝ}
    (hw : d ≤ W) (ha : 0 ≤ a)
    (hsize : (W : ℝ) ≤ B*d) (hblock : a ≤ F W) :
    (a/B^2)/(d : ℝ)^2 ≤ coefficient F d := by
  have hd := h.thick
  have hw' := hd.trans_le hw
  apply le_trans _ (h.density_le hw)
  unfold density
  rw [div_div, ← mul_pow]
  exact div_le_div₀ (ha.trans hblock) hblock (by positivity)
    (pow_le_pow_left₀ (by positivity) hsize 2)

/-- Compare two different side lengths through a common multiple.
This argument avoids floor functions and any prior limit assumption. -/
theorem common_multiple (h : Estimates F d C R) {W X : ℕ}
    (hw : 8*d ≤ W) (hx : d ≤ X) :
    density F X * (W : ℝ)^2 ≤ F W + R * W / d := by
  have hw' : 0 < W := by have := h.thick; omega
  have hx' := h.thick.trans_le hx
  have ha := h.tile X W hx hw'
  rw [Nat.mul_comm W X] at ha
  have hb := (le_abs_self _).trans (h.cut W X hw hx')
  unfold density
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (X : ℝ)^2)).mpr
  linarith

theorem cost_le_main (h : Estimates F d C R) {W : ℕ} (hw : d ≤ W) :
    F W ≤ coefficient F d * (W : ℝ)^2 := by
  have hw' := h.thick.trans_le hw
  exact (div_le_iff₀ (by positivity : 0 < (W : ℝ)^2)).mp (h.density_le hw)

theorem large_rim (h : Estimates F d C R) {W : ℕ} (hw : 8*d ≤ W) :
    |F W - coefficient F d * (W : ℝ)^2| ≤ R * W / d := by
  have hw' : d ≤ W := by omega
  have hw'' := h.thick.trans_le hw'
  rw [abs_of_nonpos (sub_nonpos.mpr (h.cost_le_main hw'))]
  have hs : coefficient F d ≤ (F W + R * W / d) / (W : ℝ)^2 := by
    refine csSup_le (values_nonempty F d) ?_
    rintro _ ⟨X,hx,rfl⟩
    exact (le_div_iff₀ (by positivity : 0 < (W : ℝ)^2)).mpr (h.common_multiple hw hx)
  linarith [(le_div_iff₀ (by positivity : 0 < (W : ℝ)^2)).mp hs]


theorem short_rim (h : Estimates F d C R) {W : ℕ} {a : ℝ} (hw : W ≤ 8*d)
    (ha : 0 ≤ a) (ha' : a ≤ C * ((W : ℝ) / d)^2) :
    |a - coefficient F d * (W : ℝ)^2| ≤ (8*C) * W / d := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast h.thick
  have hb : (W : ℝ) / d ≤ 8 :=
    (div_le_iff₀ hd).mpr (by exact_mod_cast hw)
  have hc := h.area
  have htt : C * ((W : ℝ) / d)^2 ≤ (8*C) * W / d := by
    have := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ C * ((W : ℝ)/d) by positivity)
    calc
      _ = C * ((W : ℝ) / d) * (W / d : ℝ) := by ring
      _ ≤ C * ((W : ℝ) / d) * 8 := this
      _ = _ := by ring
  have hnon := mul_nonneg h.coefficient_nonneg (sq_nonneg (W : ℝ))
  have hmain : coefficient F d * (W : ℝ)^2 ≤ C * ((W : ℝ) / d)^2 := by
    calc
      _ ≤ C / (d : ℝ)^2 * (W : ℝ)^2 :=
        mul_le_mul_of_nonneg_right h.coefficient_upper (sq_nonneg _)
      _ = _ := by rw [div_pow]; ring
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem uniform_free (h : Estimates F d C R) {W : ℕ} (hw : d ≤ W) :
    |F W - coefficient F d * (W : ℝ)^2| ≤ (8*C + 2*R) * W / d := by
  have hc := h.area
  have hr := h.rim
  by_cases hh : 8*d ≤ W
  · apply (h.large_rim hh).trans
    have : R ≤ 8*C + 2*R := by linarith
    gcongr
  · apply (h.short_rim (le_of_not_ge hh) (h.cost W hw) (h.upper W hw)).trans
    have : 8*C ≤ 8*C + 2*R := by linarith
    gcongr

theorem uniform_periodic (h : Estimates F d C R) (p : Periodic F G d C R)
    {W : ℕ} (hw : d ≤ W) (hp : 3 ≤ W) :
    |G W - coefficient F d * (W : ℝ)^2| ≤ (8*C + 2*R) * W / d := by
  have hc := h.area
  have hr := h.rim
  by_cases hh : 8*d ≤ W
  · refine (abs_sub_le _ (F W) _).trans ?_
    apply (add_le_add (p.cut W hh hp) (h.large_rim hh)).trans
    calc
      _ = (2*R) * W / d := by ring
      _ ≤ _ := by
        have : 2*R ≤ 8*C + 2*R := by linarith
        gcongr
  · apply (h.short_rim (le_of_not_ge hh) (p.cost W hw hp) (p.upper W hw hp)).trans
    have : 8*C ≤ 8*C + 2*R := by linarith
    gcongr

theorem limit_of_rim {S : ℕ → ℝ} {a M : ℝ} (hd : 0 < d)
    (h : ∀ᶠ W : ℕ in atTop, |S W - a * (W : ℝ)^2| ≤ M * W / d) :
    Tendsto (density S) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun W : ℕ ↦ (M / d) / (W : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h, eventually_ge_atTop d] with W hW hw
  have hw' := hd.trans_le hw
  have hw'' : (0 : ℝ) < W := by exact_mod_cast hw'
  rw [Real.norm_eq_abs, density, div_sub' (by positivity), abs_div,
    abs_of_nonneg (sq_nonneg (W : ℝ))]
  rw [mul_comm ((W : ℝ)^2) a]
  calc
    _ ≤ (M * W / d) / (W : ℝ)^2 := div_le_div_of_nonneg_right hW (sq_nonneg _)
    _ = _ := by field_simp

theorem free_limit (h : Estimates F d C R) :
    Tendsto (density F) atTop (𝓝 (coefficient F d)) := by
  apply limit_of_rim (M := 8*C + 2*R) h.thick
  filter_upwards [eventually_ge_atTop d] with W hW using h.uniform_free hW

theorem periodic_limit (h : Estimates F d C R) (p : Periodic F G d C R) :
    Tendsto (density G) atTop (𝓝 (coefficient F d)) := by
  apply limit_of_rim (M := 8*C + 2*R) h.thick
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop 3] with W hW h3
    using h.uniform_periodic p hW h3

end Estimates


/-- The full reduction from geometric patch certificates to the film
coefficient, both boundary conditions and both limits. At fixed aspect,
one positive cost is enough. Here a may be taken to be 2c²/3 by
'contact_lower' and 'terminal_cost' after terminal wiring. -/
theorem film_from_covers {d : ℕ} {F G : ℕ → ℝ} {a B C R : ℝ}
    (hd : 0 < d) (hc : 0 ≤ C) (hr : 0 ≤ R) (ha : 0 ≤ a)
    (hfree : ∀ W, d ≤ W → 0 ≤ F W ∧ F W ≤ C * ((W : ℝ) / d)^2)
    (hper : ∀ W, d ≤ W → 3 ≤ W → 0 ≤ G W ∧ G W ≤ C * ((W : ℝ) / d)^2)
    (hblock : ∃ W, d ≤ W ∧ (W : ℝ) ≤ B*d ∧ a ≤ F W)
    (htile : ∀ W k : ℕ, d ≤ W → 0 < k → (k : ℝ)^2 * F W ≤ F (k*W))
    (hcut : ∀ W k : ℕ, 8*d ≤ W → 0 < k →
      Cover (F (k*W)) ((k : ℝ)^2 * F W) ((k : ℝ)^2 * (R * W / d)))
    (hside : ∀ W, 8*d ≤ W → 3 ≤ W → Cover (G W) (F W) (R * W / d)) :
    let f := coefficient F d
    (a/B^2)/(d : ℝ)^2 ≤ f ∧ f ≤ C/(d : ℝ)^2 ∧
    Tendsto (density F) atTop (𝓝 f) ∧ Tendsto (density G) atTop (𝓝 f) ∧
    (∀ W, d ≤ W → |F W - f * (W : ℝ)^2| ≤ (8*C + 12*R) * W / d) ∧
    (∀ W, d ≤ W → 3 ≤ W → |G W - f * (W : ℝ)^2| ≤ (8*C + 12*R) * W / d) := by
  have h : Estimates F d C (6*R) := by
    refine ⟨hd, hc, by positivity, fun W hw ↦ (hfree W hw).1,
      fun W hw ↦ (hfree W hw).2, htile, ?_⟩
    intro W k hw hk
    exact (Cover.bound (by positivity) (hcut W k hw hk)).trans_eq (by ring)
  have p : Periodic F G d C (6*R) := by
    refine ⟨fun W hw hp ↦ (hper W hw hp).1, fun W hw hp ↦ (hper W hw hp).2, ?_⟩
    intro W hw hp
    exact (Cover.bound (by positivity) (hside W hw hp)).trans_eq (by ring)
  obtain ⟨W, hw, hB, hcost⟩ := hblock
  refine ⟨h.coefficient_lower hw ha hB hcost, h.coefficient_upper, h.free_limit,
    h.periodic_limit p, ?_, ?_⟩
  · intro X hx
    exact (h.uniform_free hx).trans_eq (by ring)
  · intro X hx hp
    exact (h.uniform_periodic p hx hp).trans_eq (by ring)

end
end Winding.Film
