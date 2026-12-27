import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
## A finite Ising cylinder from its spin Hamiltonian

A layer is an arbitrary finite set of sites with a finite set of ordered
pairs representing its transverse bonds. Choose one orientation per bond.
The longitudinal interaction couples corresponding sites. Periodic and
antiperiodic sums include one final bond per site, at the same coupling.
No limiting estimates or bulk physics are used here.
-/

noncomputable section

open Finset
namespace Winding.Cylinder

abbrev Row (ι : Type*) := ι → Bool

def spin (s : Bool) : ℝ := if s then 1 else -1

variable {ι : Type*}

def flip (u : Row ι) : Row ι := fun i => !(u i)

@[simp] theorem spin_flip (u : Row ι) (i : ι) : spin (flip u i) = -spin (u i) := by
  unfold flip
  cases u i <;> simp [spin]

@[simp] theorem flip_flip (u : Row ι) : flip (flip u) = u := by
  funext i
  simp [flip]

variable (E : Finset (ι × ι)) (K : ℝ)

def horizontal (u : Row ι) := ∑ e ∈ E, spin (u e.1) * spin (u e.2)

@[simp] theorem horizontal_flip (u : Row ι) : horizontal E (flip u) = horizontal E u := by
  simp [horizontal]

variable [Fintype ι]

def vertical (u v : Row ι) := ∑ i, spin (u i) * spin (v i)

@[simp] theorem vertical_flip (u v : Row ι) : vertical u (flip v) = -vertical u v := by
  simp [vertical, sum_neg_distrib]

def kernel : Matrix (Row ι) (Row ι) ℝ := Matrix.of fun u v =>
  Real.exp (K * (horizontal E u / 2 + vertical u v + horizontal E v / 2))

theorem kernel_pos (u v : Row ι) : 0 < kernel E K u v := Real.exp_pos _

theorem kernel_symm (u v : Row ι) : kernel E K u v = kernel E K v u := by
  have h : vertical u v = vertical v u := by
    unfold vertical
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [kernel, Matrix.of_apply, h]
  ring_nf

theorem kernel_flip (u v : Row ι) :
    kernel E K (flip u) (flip v) = kernel E K u v := by
  have h : vertical (flip u) (flip v) = vertical u v := by
    unfold vertical
    simp
  simp only [kernel, Matrix.of_apply, h, horizontal_flip]

/-- With n internal layers, a path contributes n+1 sets of vertical bonds
and the transverse energies of its n+1 starting layers, each once. -/
def energy : (n : ℕ) → Row ι → Row ι → (Fin n → Row ι) → ℝ
  | 0, u, v, _ => horizontal E u + vertical u v
  | n+1, u, v, f =>
    horizontal E u + vertical u (f 0) + energy n (f 0) v (Fin.tail f)

variable [DecidableEq ι]

def pathSum (n : ℕ) (u v : Row ι) :=
  ∑ f : Fin n → Row ι, Real.exp (K * energy E n u v f)

theorem path_step (n : ℕ) (u v : Row ι) :
    pathSum E K (n+1) u v =
      ∑ z, Real.exp (K * (horizontal E u + vertical u z)) * pathSum E K n z v := by
  unfold pathSum
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Row ι)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  change Real.exp (K * energy E (n+1) u v (Fin.cons z f)) = _
  rw [energy, Fin.cons_zero, Fin.tail_cons, mul_add, Real.exp_add]

/-- Exact correction for half layers at the two free ends. -/
theorem path_kernel (n : ℕ) (u v : Row ι) :
    pathSum E K n u v = Real.exp (K * (horizontal E u - horizontal E v) / 2) *
      (kernel E K ^ (n+1)) u v := by
  induction n generalizing u with
  | zero =>
    simp only [pathSum, energy, Finset.sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_smul, Nat.zero_add, pow_one, kernel, Matrix.of_apply]
    rw [← Real.exp_add]
    ring_nf
  | succ n ih =>
    rw [path_step, pow_succ' (kernel E K) (n+1), Matrix.mul_apply, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [ih, ← mul_assoc, ← mul_assoc]
    simp only [kernel, Matrix.of_apply, ← Real.exp_add]
    ring_nf

def periodic (n : ℕ) := ∑ u, pathSum E K n u u

def antiperiodic (n : ℕ) := ∑ u, pathSum E K n u (flip u)

/-- The seam changes only the final vertical interaction, by vertical_flip. -/
def reversal : Matrix (Row ι) (Row ι) ℝ :=
  Matrix.of fun v u => if v = flip u then 1 else 0

theorem periodic_trace (n : ℕ) :
    periodic E K n = (kernel E K ^ (n+1)).trace := by
  simp [periodic, path_kernel, Matrix.trace]

theorem antiperiodic_trace (n : ℕ) :
    antiperiodic E K n = (kernel E K ^ (n+1) * reversal).trace := by
  simp [antiperiodic, path_kernel, Matrix.trace, Matrix.mul_apply, reversal]

theorem reversal_commutes :
    kernel E K * reversal = reversal * kernel E K := by
  have h (u v : Row ι) : u = flip v ↔ v = flip u := by
    constructor <;> intro he <;> subst_vars <;> simp
  ext u v
  have h1 : (kernel E K * reversal (ι:=ι)) u v = kernel E K u (flip v) := by
    simp [Matrix.mul_apply, reversal]
  have h2 : (reversal (ι:=ι) * kernel E K) u v = kernel E K (flip u) v := by
    simp only [Matrix.mul_apply, reversal, Matrix.of_apply]
    simp_rw [h u]
    simp
  rw [h1, h2]
  simpa using (kernel_flip E K u (flip v)).symm

/-! ### Strict positive definiteness by a bond expansion -/

/-- Restrict a state to a subset, padding the unused sites with false. -/
def restrictRow (A : Finset ι) (u : Row ι) : Row ι :=
  fun i => if i ∈ A then u i else false

omit [Fintype ι] in
theorem restrict_iff (A : Finset ι) (u v : Row ι) :
    restrictRow A u = restrictRow A v ↔ ∀ i ∈ A, u i = v i := by
  constructor
  · intro he i hi
    simpa [restrictRow, hi] using congrFun he i
  · intro he
    funext i
    by_cases h : i ∈ A
    · simp [restrictRow, h, he i h]
    · simp [restrictRow, h]

@[simp] theorem restrict_full (u : Row ι) : restrictRow univ u = u := by
  funext i
  simp [restrictRow]

def weight (A : Finset ι) :=
  (Real.exp K - Real.exp (-K)) ^ A.card *
  Real.exp (-K) ^ (univ \ A).card

theorem weight_pos (hK : 0 < K) (A : Finset ι) : 0 < weight K A := by
  have hd : 0 < Real.exp K - Real.exp (-K) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  unfold weight
  positivity

theorem site_expansion (x y : Bool) :
    Real.exp (K * (spin x * spin y)) =
      (Real.exp K - Real.exp (-K)) * (if x = y then 1 else 0) + Real.exp (-K) := by
  cases x <;> cases y <;> simp [spin]

theorem bond_expansion (u v : Row ι) :
    Real.exp (K * vertical u v) =
      ∑ A ∈ (univ : Finset ι).powerset,
        weight K A * (if restrictRow A u = restrictRow A v then 1 else 0) := by
  unfold vertical
  rw [mul_sum, Real.exp_sum]
  simp_rw [site_expansion]
  rw [prod_add]
  apply sum_congr rfl
  intro A _
  rw [prod_mul_distrib, prod_boole, prod_const, prod_const]
  simp only [restrict_iff]
  unfold weight
  ring_nf

def side (u : Row ι) := Real.exp (K * horizontal E u / 2)

omit [DecidableEq ι] in
theorem kernel_factor (u v : Row ι) :
    kernel E K u v = side E K u * Real.exp (K * vertical u v) * side E K v := by
  simp only [kernel, Matrix.of_apply, side, ← Real.exp_add]
  ring_nf

def part (A : Finset ι) (g : Row ι → ℝ) (z : Row ι) :=
  ∑ u, if restrictRow A u = z then g u else 0

/-- Group the quadratic form for an open bond set A by the common spin
assignment on A. -/
theorem sum_squares (A : Finset ι) (g : Row ι → ℝ) :
    (∑ u, ∑ v, g u * ((if restrictRow A u = restrictRow A v then 1 else 0) * g v)) =
    ∑ z, part A g z ^ 2 := by
  have h (z : Row ι) : part A g z ^ 2 =
      ∑ u, if restrictRow A u = z then g u * part A g z else 0 := by
    rw [sq]
    conv_lhs => lhs; unfold part
    rw [sum_mul]
    simp only [ite_mul, zero_mul]
  simp_rw [h]
  rw [sum_comm (s := (univ : Finset (Row ι))) (f := fun z u =>
    if restrictRow A u = z then g u * part A g z else 0)]
  apply sum_congr rfl
  intro u _
  rw [sum_ite_eq, if_pos (mem_univ _)]
  unfold part
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : restrictRow A u = restrictRow A v
  · simp [h]
  · simp [h, Ne.symm h]

/-- A direct sum of squares for the unfactorized matrix. -/
theorem quadratic_identity (f : Row ι → ℝ) :
    (∑ u, f u * ∑ v, kernel E K u v * f v) =
    ∑ A ∈ (univ : Finset ι).powerset,
      weight K A * ∑ z, part A (fun v => side E K v * f v) z ^ 2 := by
  let g : Row ι → ℝ := fun v => side E K v * f v
  let term := fun (A : Finset ι) (u v : Row ι) =>
    g u * ((if restrictRow A u = restrictRow A v then 1 else 0) * g v)
  have he (u v : Row ι) :
      f u * (kernel E K u v * f v) =
      ∑ A ∈ (univ : Finset ι).powerset, weight K A * term A u v := by
    rw [kernel_factor, bond_expansion, mul_sum, sum_mul, sum_mul, mul_sum]
    apply sum_congr rfl
    intro A _
    unfold term g
    ring
  calc
    _ = ∑ u, ∑ v, ∑ A ∈ (univ : Finset ι).powerset, weight K A * term A u v := by
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      exact sum_congr rfl fun v _ => he u v
    _ = ∑ u, ∑ A ∈ (univ : Finset ι).powerset, ∑ v, weight K A * term A u v := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      rw [← sum_squares]
      simp_rw [mul_sum]
      rfl

theorem kernel_positive_definite (hK : 0 < K) : (kernel E K).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext u v
    simpa using kernel_symm E K v u
  intro f hf
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
  rw [quadratic_identity]
  apply sum_pos'
  · intro A _
    exact mul_nonneg (weight_pos K hK A).le (sum_nonneg fun _ _ => sq_nonneg _)
  · refine ⟨univ, mem_powerset.mpr (Subset.rfl), mul_pos (weight_pos K hK _) ?_⟩
    obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
      by_contra! h
      exact hf (funext h)
    apply sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨u, mem_univ u, ?_⟩
    simp [part, side]
    exact sq_pos_of_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hu)

/-! ### From a positive eigenpair to stationary ratios

The existence of a normalized positive Perron pair is an input in this
section. No mixing estimate is used in the identities below.
-/

structure Perron (E : Finset (ι × ι)) (K : ℝ) where
  ψ : Row ι → ℝ
  r : ℝ
  pos : 0 < r
  entry : ∀ u, 0 < ψ u
  norm : ∑ u, ψ u ^ 2 = 1
  eigen : ∀ u, ∑ v, kernel E K u v * ψ v = r * ψ u

namespace Perron
variable {E K} (p : Perron E K)

def prob (u : Row ι) := p.ψ u ^ 2

def step : Matrix (Row ι) (Row ι) ℝ :=
  Matrix.of fun u v => kernel E K u v * p.ψ v / (p.r * p.ψ u)

theorem normalized : ∑ u, p.prob u = 1 := p.norm

private theorem div_sum_const {X : Type*} [Fintype X] (g : X → ℝ) (r : ℝ) :
    (∑ x, g x) / r = ∑ x, g x / r := by
  simp only [div_eq_mul_inv, sum_mul]

theorem row (u : Row ι) : ∑ v, p.step u v = 1 := by
  simp only [step, Matrix.of_apply, ← div_sum_const, p.eigen]
  exact div_self (mul_pos p.pos (p.entry u)).ne'

theorem positive (u v : Row ι) : 0 < p.step u v :=
  div_pos (mul_pos (kernel_pos E K u v) (p.entry v)) (mul_pos p.pos (p.entry u))

theorem balance (u v : Row ι) : p.prob u * p.step u v = p.prob v * p.step v u := by
  have hr := p.pos
  have hu := p.entry u
  have hv := p.entry v
  simp only [prob, step, Matrix.of_apply, kernel_symm E K v u]
  field_simp

theorem stationary (v : Row ι) : ∑ u, p.prob u * p.step u v = p.prob v := by
  calc
    _ = ∑ u, p.prob v * p.step v u := sum_congr rfl fun u _ => p.balance u v
    _ = _ := by rw [← mul_sum, p.row, mul_one]

theorem power (n : ℕ) (u v : Row ι) :
    (p.step ^ n) u v = (kernel E K ^ n) u v * p.ψ v / (p.r ^ n * p.ψ u) := by
  have hr := p.pos
  have hu := p.entry u
  have hv := p.entry v
  induction n generalizing u with
  | zero =>
    by_cases h : u = v
    · subst v
      simp [hu.ne']
    · simp [h]
  | succ n ih =>
    rw [pow_succ' p.step, pow_succ' (kernel E K), Matrix.mul_apply, Matrix.mul_apply,
      sum_mul, div_sum_const]
    apply sum_congr rfl
    intro w _
    have hw := p.entry w
    rw [ih w hw]
    simp only [step, Matrix.of_apply, pow_succ]
    field_simp

theorem stationary_ratio (n : ℕ) (u v : Row ι) :
    (p.prob u * (p.step ^ n) u v) / (p.prob u * p.prob v) =
    (kernel E K ^ n) u v / (p.r ^ n * p.ψ u * p.ψ v) := by
  have hr := p.pos
  have hu := p.entry u
  have hv := p.entry v
  rw [p.power]
  unfold prob
  field_simp

theorem compare (n : ℕ) {c C : ℝ}
    (bounds : ∀ u v, c ≤ (kernel E K ^ n) u v / (p.r ^ n * p.ψ u * p.ψ v) ∧
      (kernel E K ^ n) u v / (p.r ^ n * p.ψ u * p.ψ v) ≤ C) :
    ∀ u v, c * p.prob v ≤ (p.step ^ n) u v ∧ (p.step ^ n) u v ≤ C * p.prob v := by
  intro u v
  have hu : 0 < p.prob u := pow_pos (p.entry u) _
  have hv : 0 < p.prob v := pow_pos (p.entry v) _
  have h := bounds u v
  rw [← p.stationary_ratio, le_div_iff₀ (mul_pos hu hv), div_le_iff₀ (mul_pos hu hv)] at h
  constructor
  · apply le_of_mul_le_mul_left _ hu
    linarith [h.1]
  · apply le_of_mul_le_mul_left _ hu
    linarith [h.2]

end Perron

end Winding.Cylinder
