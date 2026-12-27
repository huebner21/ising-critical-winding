import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Layer magnetization detects the first excited eigenvalue

A row is the set of sites with spin +1. A nonconstant increasing function
has strictly positive covariance with the row spin sum under any associated,
full-support row law. Given the finite spectral expansion of the connected
row correlation, this proves its logarithmic decay rate. All limits are at
fixed transverse size.
-/

namespace Winding.Magnetization
open Filter Topology
noncomputable section

section Spins
variable {ι : Type*} [DecidableEq ι]

def spin (i : ι) (s : Finset ι) : ℝ := if i ∈ s then 1 else -1

theorem spin_increasing (i : ι) : Monotone (spin i) := by
  intro s t hst
  by_cases h : i ∈ s
  · simp [spin, h, hst h]
  · unfold spin
    rw [if_neg h]
    split <;> norm_num

variable [Fintype ι]

def total (s : Finset ι) : ℝ := ∑ i, spin i s

def mean (p f : Finset ι → ℝ) : ℝ := ∑ s, p s * f s

def cov (p f g : Finset ι → ℝ) : ℝ :=
  (∑ s, p s * f s * g s) - mean p f * mean p g

def Associated (p : Finset ι → ℝ) : Prop :=
  ∀ f g : Finset ι → ℝ, Monotone f → Monotone g → 0 ≤ cov p f g

omit [DecidableEq ι] in
theorem cov_sub (p f g h : Finset ι → ℝ) :
    cov p (fun s ↦ f s - g s) h = cov p f h - cov p g h := by
  simp only [cov, mean, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem cov_total (p g : Finset ι → ℝ) :
    cov p g total = ∑ i, cov p g (spin i) := by
  have ht : mean p total = ∑ i, mean p (spin i) := by
    simp only [mean, total, Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold cov
  rw [ht, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  simp only [total, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem strict_flip {g : Finset ι → ℝ} (hg : Monotone g)
    (hne : g ∅ < g Finset.univ) :
    ∃ (i : ι) (s : Finset ι), i ∉ s ∧ g s < g (insert i s) := by
  by_contra h
  have he (s : Finset ι) : g s = g ∅ := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i t hi ih =>
      have h' : g (insert i t) ≤ g t :=
        le_of_not_gt fun hlt ↦ h ⟨i, t, hi, hlt⟩
      exact (le_antisymm h' (hg (Finset.subset_insert i t))).trans ih
  exact hne.ne (he Finset.univ).symm

theorem mean_spin_lt_one {p : Finset ι → ℝ} (hp : ∀ s, 0 < p s)
    (hn : ∑ s, p s = 1) (i : ι) : mean p (spin i) < 1 := by
  have h : 0 < ∑ s, (p s - p s * spin i s) := by
    apply Finset.sum_pos'
    · intro s _
      have h0 := hp s
      unfold spin
      split <;> linarith
    · refine ⟨∅, Finset.mem_univ _, ?_⟩
      simp only [spin, Finset.notMem_empty, if_false]
      linarith [hp ∅]
  rw [Finset.sum_sub_distrib, hn] at h
  exact sub_pos.mp h

/-- Freeze one site to minus. The difference is nonnegative, vanishes
unless the original site was plus and is positive on a favorable edge. -/
theorem strict_site {p g : Finset ι → ℝ} (hp : ∀ s, 0 < p s)
    (hn : ∑ s, p s = 1) (hfk : Associated p) (hg : Monotone g)
    {i : ι} {s : Finset ι} (hi : i ∉ s) (h : g s < g (insert i s)) :
    0 < cov p g (spin i) := by
  let f (z : Finset ι) := g (z.erase i)
  let d (z : Finset ι) := g z - f z
  have hf : Monotone f := fun _ _ hab ↦ hg (Finset.erase_subset_erase i hab)
  have hd : 0 < mean p d := by
    apply Finset.sum_pos'
    · intro z _
      exact mul_nonneg (hp z).le (sub_nonneg.mpr (hg (Finset.erase_subset i z)))
    · refine ⟨insert i s, Finset.mem_univ _, mul_pos (hp _) ?_⟩
      simpa only [d, f, Finset.erase_insert hi] using (sub_pos.mpr h)
  have he : (∑ z, p z * d z * spin i z) = mean p d := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : i ∈ z
    · simp [spin, hz]
    · simp [d, f, Finset.erase_eq_of_notMem hz]
  have hs : 0 < cov p d (spin i) := by
    unfold cov
    rw [he]
    exact sub_pos.mpr (mul_lt_of_lt_one_right hd (mean_spin_lt_one hp hn i))
  unfold d at hs
  rw [cov_sub] at hs
  exact lt_of_le_of_lt (hfk f (spin i) hf (spin_increasing i)) (sub_pos.mp hs)

/-- Strict spectral overlap does not require simplicity of the eigenspace. -/
theorem overlap {p g : Finset ι → ℝ} (hp : ∀ s, 0 < p s)
    (hn : ∑ s, p s = 1) (hfk : Associated p) (hg : Monotone g)
    (hne : g ∅ < g Finset.univ) : 0 < cov p g total := by
  obtain ⟨i,s,hi,h⟩ := strict_flip hg hne
  rw [cov_total]
  exact Finset.sum_pos' (fun j _ ↦ hfk g _ hg (spin_increasing j))
    ⟨i, Finset.mem_univ _, strict_site hp hn hfk hg hi h⟩

end Spins


/-- The logarithmic rate of a single exponential with a fixed prefactor. -/
theorem one_rate {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ -Real.log (a * r^n) / n) atTop (𝓝 (-Real.log r)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log a)
  have he := ht.const_sub (-Real.log r)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [Real.log_mul ha.ne' (pow_pos hr n).ne', Real.log_pow]
  field_simp
  ring

/-- Finite positive spectral weights with a visible top eigenvalue.
The bounds on the prefactors are deliberately allowed to depend on width. -/
theorem spectral_rate {A : Type*} [Fintype A] {a r : A → ℝ} {j : A}
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ ρ)
    (hj : r j = ρ) (ha : 0 < a j ^ 2) :
    Tendsto (fun n : ℕ ↦ -Real.log (∑ i, a i^2 * r i^n) / n)
      atTop (𝓝 (-Real.log ρ)) := by
  have hsum : a j ^ 2 ≤ ∑ i, a i ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ a i^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hlo (n : ℕ) : a j^2 * ρ^n ≤ ∑ i, a i^2 * r i^n := by
    rw [← hj]
    exact Finset.single_le_sum (f := fun i ↦ a i^2 * r i^n)
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr i).1 n)) (Finset.mem_univ j)
  have hhi (n : ℕ) : ∑ i, a i^2 * r i^n ≤ (∑ i, a i^2) * ρ^n := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hr i).1 (hr i).2 n) (sq_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (one_rate (ha.trans_le hsum) hρ) (one_rate ha hρ) ?_ ?_
  · refine .of_forall fun n ↦ div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    exact Real.log_le_log ((mul_pos ha (pow_pos hρ n)).trans_le (hlo n)) (hhi n)
  · refine .of_forall fun n ↦ div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
    exact Real.log_le_log (mul_pos ha (pow_pos hρ n)) (hlo n)

/-- At fixed width, the logarithmic decay rate of the connected layer
magnetization correlation equals the transfer gap. The hypotheses give
the reversible finite spectral expansion in a basis chosen to include
one increasing nonconstant first eigenfunction. -/
theorem inverse_length {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A]
    {p : Finset ι → ℝ} {v : A → Finset ι → ℝ} {r : A → ℝ} {j : A}
    {ρ : ℝ} {C : ℕ → ℝ}
    (hp : ∀ s, 0 < p s) (hn : ∑ s, p s = 1) (hfk : Associated p)
    (hg : Monotone (v j)) (hne : v j ∅ < v j Finset.univ)
    (hρ : 0 < ρ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ ρ) (hj : r j = ρ)
    (he : ∀ n : ℕ, C n = ∑ i, cov p (v i) total ^ 2 * r i ^ n) :
    Tendsto (fun n : ℕ ↦ -Real.log (C n) / n) atTop (𝓝 (-Real.log ρ)) := by
  simp_rw [he]
  exact spectral_rate (a := fun i ↦ cov p (v i) total) hρ hr hj
    (pow_pos (overlap hp hn hfk hg hne) 2)


section Kernel
variable {ι A : Type*} [DecidableEq ι] [Fintype ι] [Fintype A]

/-- Joint law minus product law, tested against the two layer sums. -/
def connected (p : Finset ι → ℝ) (P : ℕ → Finset ι → Finset ι → ℝ) (n : ℕ) :=
  ∑ x, ∑ y, p x * (P n x y - p y) * total x * total y

/-- Scalar expansion from an expansion of the n-step transition kernel.
The vectors v index the nonconstant mean-zero modes. -/
theorem connected_expansion {p : Finset ι → ℝ} {v : A → Finset ι → ℝ}
    {r : A → ℝ} {P : ℕ → Finset ι → Finset ι → ℝ}
    (hv : ∀ i, mean p (v i) = 0)
    (hP : ∀ n x y, P n x y = p y * (1 + ∑ i, v i x * v i y * r i ^ n)) (n : ℕ) :
    connected p P n = ∑ i, cov p (v i) total ^ 2 * r i ^ n := by
  let z (i : A) (s : Finset ι) := p s * v i s * total s
  have he (i : A) : cov p (v i) total = ∑ x, z i x := by simp [cov, hv i, z]
  have hi (x y : Finset ι) :
      p x * (P n x y - p y) * total x * total y =
        ∑ i, z i x * z i y * r i ^ n := by
    rw [hP, mul_add, mul_one, add_sub_cancel_left]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by unfold z; ring
  unfold connected
  simp_rw [hi]
  calc
    _ = ∑ x, ∑ i, ∑ y, z i x * z i y * r i ^ n :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, z i x * z i y * r i ^ n := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he i, sq, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]

/-- Kernel form of the inverse longitudinal correlation length. -/
theorem inverse_length_kernel {p : Finset ι → ℝ} {v : A → Finset ι → ℝ}
    {r : A → ℝ} {j : A} {ρ : ℝ} {P : ℕ → Finset ι → Finset ι → ℝ}
    (hp : ∀ s, 0 < p s) (hn : ∑ s, p s = 1) (hfk : Associated p)
    (hg : Monotone (v j)) (hne : v j ∅ < v j Finset.univ)
    (hρ : 0 < ρ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ ρ) (hj : r j = ρ)
    (hv : ∀ i, mean p (v i) = 0)
    (hP : ∀ n x y, P n x y = p y * (1 + ∑ i, v i x * v i y * r i ^ n)) :
    Tendsto (fun n : ℕ ↦ -Real.log (connected p P n) / n) atTop (𝓝 (-Real.log ρ)) :=
  inverse_length hp hn hfk hg hne hρ hr hj (connected_expansion hv hP)
end Kernel

end
end Winding.Magnetization
