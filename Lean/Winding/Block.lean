import Winding.Shell

/-!
# From conditioned pairs to correlated free blocks

The law p is the free interior law, r is the marginal on the neighboring
outer shell in the infinite state, and q ξ is the interior law for shell
assignment ξ. All three are finite. The joint-state identity is expressed
by the iterated expectation in the bulk pair hypothesis.

The hypotheses encode the signed-field covariance theorem (DSS),
absolute bounds for means under arbitrary boundary signs, a bulk pair
lower bound and upper bounds on sums of free pairs. No critical exponent
appears. For the zero-field blocks all first moments vanish, so raw
second moments are covariances.
-/

namespace Winding.Block

open Finset Winding.Shell

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

def pair (p : Law Ω) (X Y : Ω → ℝ) : ℝ :=
  p.mean (fun ω => X ω * Y ω)

/-- The loss when restricting a pair to the free domain is at most the
square of a uniform bound on the absolute conditional magnetizations. -/
theorem free_pair (p : Law Ω) (r : Law Ξ) (q : Ξ → Law Ω) (X Y : Ω → ℝ)
    {M : ℝ}
    (dss : ∀ ξ, pair (q ξ) X Y - (q ξ).mean X * (q ξ).mean Y ≤ pair p X Y)
    (hx : ∀ ξ, |(q ξ).mean X| ≤ M) (hy : ∀ ξ, |(q ξ).mean Y| ≤ M) :
    r.mean (fun ξ => pair (q ξ) X Y) ≤ pair p X Y + M ^ 2 := by
  have h (ξ : Ξ) : pair (q ξ) X Y ≤ pair p X Y + M ^ 2 := by
    have hu : (q ξ).mean X * (q ξ).mean Y ≤ M ^ 2 := by
      apply (le_abs_self _).trans
      rw [abs_mul, sq]
      exact mul_le_mul (hx ξ) (hy ξ) (abs_nonneg _) ((abs_nonneg _).trans (hx ξ))
    linarith only [hu, dss ξ]
  simpa only [Law.const] using r.mono (X := fun ξ => pair (q ξ) X Y)
    (Y := fun _ => pair p X Y + M ^ 2) h

variable {I J : Type*} [Fintype I] [Fintype J]

def block (X : I → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, X i ω

lemma pair_block (p : Law Ω) (X : I → Ω → ℝ) (Y : J → Ω → ℝ) :
    pair p (block X) (block Y) = ∑ i, ∑ j, pair p (X i) (Y j) := by
  simp only [pair, block, sum_mul]
  simp only [mul_sum]
  rw [Law.sum_mean p (fun i ω => ∑ j, X i ω * Y j ω)]
  exact sum_congr rfl fun i _ => Law.sum_mean p (fun j ω => X i ω * Y j ω)

lemma lower_block (p : Law Ω) (X : I → Ω → ℝ) (Y : J → Ω → ℝ)
    {g : ℝ} (h : ∀ i j, g ≤ pair p (X i) (Y j)) :
    Fintype.card I * (Fintype.card J * g) ≤ pair p (block X) (block Y) := by
  rw [pair_block]
  have hs : (∑ _i : I, ∑ _j : J, g) ≤ ∑ i, ∑ j, pair p (X i) (Y j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  simpa using hs

lemma upper_block (p : Law Ω) (X : I → Ω → ℝ)
    {C g : ℝ} (h : ∀ i, ∑ j, pair p (X i) (X j) ≤ Fintype.card I * (C * g)) :
    p.mean (fun ω => block X ω ^ 2) ≤ (Fintype.card I : ℝ) ^ 2 * (C * g) := by
  have hs : ∑ i, ∑ j, pair p (X i) (X j) ≤
      ∑ _i : I, Fintype.card I * (C * g) := sum_le_sum fun i _ => h i
  rw [← pair_block] at hs
  simpa [pair, sq, mul_assoc] using hs

/-- The lower bound before squaring, positive for nonempty blocks and g > 0. -/
theorem free_cross (p : Law Ω) (r : Law Ξ) (q : Ξ → Law Ω)
    (X : I → Ω → ℝ) (Y : J → Ω → ℝ) {M g : ℝ}
    (hsmall : M ^ 2 ≤ g / 2)
    (dss : ∀ i j ξ, pair (q ξ) (X i) (Y j) -
      (q ξ).mean (X i) * (q ξ).mean (Y j) ≤ pair p (X i) (Y j))
    (hx : ∀ i ξ, |(q ξ).mean (X i)| ≤ M)
    (hy : ∀ j ξ, |(q ξ).mean (Y j)| ≤ M)
    (bulk : ∀ i j, g ≤ r.mean (fun ξ => pair (q ξ) (X i) (Y j))) :
    Fintype.card I * (Fintype.card J * (g / 2)) ≤ pair p (block X) (block Y) := by
  have hf (i : I) (j : J) : g / 2 ≤ pair p (X i) (Y j) := by
    have h := free_pair p r q (X i) (Y j) (dss i j) (hx i) (hy j)
    linarith only [h, bulk i j, hsmall]
  exact lower_block p X Y hf

/-- Two blocks of any sizes. For the application, the block side length
is a small fixed fraction of the free domain radius. The explicit input
M² ≤ g/2 expresses the choice of that fraction, where g is a common lower
bound for all cross pairs in the bulk state. The conclusion has the
form used by the finite weighted FK contact lemma. -/
theorem free_blocks (p : Law Ω) (r : Law Ξ) (q : Ξ → Law Ω)
    (X : I → Ω → ℝ) (Y : J → Ω → ℝ) {M g C : ℝ}
    (hc : 0 < C) (hsmall : M ^ 2 ≤ g / 2)
    (dss : ∀ i j ξ, pair (q ξ) (X i) (Y j) -
      (q ξ).mean (X i) * (q ξ).mean (Y j) ≤ pair p (X i) (Y j))
    (hx : ∀ i ξ, |(q ξ).mean (X i)| ≤ M)
    (hy : ∀ j ξ, |(q ξ).mean (Y j)| ≤ M)
    (bulk : ∀ i j, g ≤ r.mean (fun ξ => pair (q ξ) (X i) (Y j)))
    (rowX : ∀ i, ∑ j, pair p (X i) (X j) ≤ Fintype.card I * (C * g))
    (rowY : ∀ i, ∑ j, pair p (Y i) (Y j) ≤ Fintype.card J * (C * g)) :
    (1 / (2 * C)) ^ 2 *
        (p.mean (fun ω => block X ω ^ 2) * p.mean (fun ω => block Y ω ^ 2)) ≤
      p.mean (fun ω => block X ω * block Y ω) ^ 2 := by
  have hg : 0 ≤ g := by nlinarith [sq_nonneg M]
  have hl := free_cross p r q X Y hsmall dss hx hy bulk
  have hY : 0 ≤ p.mean (fun ω => block Y ω ^ 2) :=
    (sq_nonneg _).trans (p.sq_mean (block Y))
  have hu := mul_le_mul (upper_block p X rowX) (upper_block p Y rowY) hY
    (by positivity)
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg (1 / (2 * C)))).trans
  change _ ≤ pair p (block X) (block Y) ^ 2
  calc
    _ = ((Fintype.card I : ℝ) * (Fintype.card J * (g / 2))) ^ 2 := by
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2

end Winding.Block
