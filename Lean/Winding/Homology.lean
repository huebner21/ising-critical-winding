import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate winding images

A finite sample space carries a random linear subspace. Positive association
is assumed for the tube events and separately for the suppression events in
each revealed atom. We prove the product lower bound without independence,
then identify the subspace and specialize to three axes in characteristic two.
The physical construction of the tubes and seam films remains external.
-/

namespace Winding.Homology
open scoped Classical
noncomputable section

variable {Ω ι B : Type*}

/-- Total unnormalized weight restricted to an event. -/
def mass [Fintype Ω] (p : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∑ w, if w ∈ A then p w else 0

def joint (T : ι → Set Ω) (J : Finset ι) : Set Ω := {w | ∀ i ∈ J, w ∈ T i}

/-- Only one-event versus finite intersection association is needed. -/
def Associated [Fintype Ω] (p : Ω → ℝ) (T : ι → Set Ω) : Prop :=
  ∀ (i : ι) (S : Finset ι), i ∉ S →
  mass p (T i) * mass p (joint T S) ≤
    mass p (T i ∩ joint T S) * mass p Set.univ

/-- Revealing r restricts the weights to the fiber over b. -/
def atom [DecidableEq B] (p : Ω → ℝ) (r : Ω → B) (b : B) (w : Ω) : ℝ :=
  if r w = b then p w else 0

section Mass
variable [Fintype Ω] {p : Ω → ℝ} {T : ι → Set Ω}

theorem mass_nonneg (hp : ∀ w, 0 ≤ p w) (A : Set Ω) : 0 ≤ mass p A := by
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split
  · exact hp w
  · exact le_rfl

theorem mass_mono (hp : ∀ w, 0 ≤ p w) {A D : Set Ω} (h : A ⊆ D) :
    mass p A ≤ mass p D := by
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw : w ∈ A
  · simp [hw, h hw]
  · simp only [if_neg hw]
    split
    · exact hp w
    · exact le_rfl

/-- FKG product bound, also valid for an atom of zero weight. -/
theorem joint_lower [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (hp : ∀ w, 0 ≤ p w)
    (ht : Associated p T) (J : Finset ι)
    (h : ∀ i ∈ J, c * mass p Set.univ ≤ mass p (T i)) :
    c ^ J.card * mass p Set.univ ≤ mass p (joint T J) := by
  rcases (mass_nonneg hp Set.univ).eq_or_lt with hz | hu
  · rw [← hz, mul_zero]
    exact mass_nonneg hp _
  induction J using Finset.induction_on with
  | empty =>
    have he : joint T ∅ = Set.univ := by ext; simp [joint]
    simp [he]
  | @insert i S hi ih =>
    have hi' := h i (Finset.mem_insert_self i S)
    have hs := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have hj : joint T (insert i S) = T i ∩ joint T S := by
      ext w
      simp [joint]
    rw [hj, Finset.card_insert_of_notMem hi, pow_succ]
    apply le_of_mul_le_mul_right _ hu
    apply le_trans _ (ht i S hi)
    calc
      _ = (c * mass p Set.univ) * (c^S.card * mass p Set.univ) := by ring
      _ ≤ _ := mul_le_mul hi' hs (mul_nonneg (pow_nonneg hc _) hu.le)
        (mass_nonneg hp _)

section Atoms
variable [DecidableEq B]

omit [Fintype Ω] in
theorem atom_nonneg (hp : ∀ w, 0 ≤ p w) (r : Ω → B) (b : B) :
    ∀ w, 0 ≤ atom p r b w := by
  intro w
  unfold atom
  split
  · exact hp w
  · exact le_rfl

theorem sum_atoms [Fintype B] (p : Ω → ℝ) (r : Ω → B) (A : Set Ω) :
    ∑ b, mass (atom p r b) A = mass p A := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w ∈ A
  · simp [h, atom]
  · simp [h]

/-- Selection of a revealed event A commutes with the lower bound for
an event D on each atom. No independence of A and D is assumed. -/
theorem revealed_lower [Fintype B] {A D : Set Ω} {r : Ω → B} {u : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hu : 0 ≤ u)
    (hread : ∀ w z, r w = r z → w ∈ A → z ∈ A)
    (h : ∀ b, u * mass (atom p r b) Set.univ ≤ mass (atom p r b) D) :
    u * mass p A ≤ mass p (A ∩ D) := by
  rw [← sum_atoms p r A, ← sum_atoms p r (A ∩ D), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hb := atom_nonneg hp r b
  by_cases ht : ∃ w, r w = b ∧ w ∈ A
  · obtain ⟨w, hw, hA⟩ := ht
    have he : mass (atom p r b) (A ∩ D) = mass (atom p r b) D := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : r z = b
      · simp [hread w z (hw.trans hz.symm) hA]
      · simp [atom, hz]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (mass_mono hb (Set.subset_univ A)) hu).trans (h b)
  · have he : mass (atom p r b) A = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : r w = b
      · have : w ∉ A := fun ha ↦ ht ⟨w, hw, ha⟩
        simp [this]
      · simp [atom, hw]
    rw [he, mul_zero]
    exact mass_nonneg hb _
end Atoms
end Mass


section Coordinates
variable [DecidableEq ι] (K : Type*) [Semiring K]

/-- The submodule spanned by the axes indexed by J. -/
def coordinate (J : Finset ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i, i ∉ J → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

theorem single_mem (J : Finset ι) {i : ι} (hi : i ∈ J) :
    Pi.single i (1 : K) ∈ coordinate K J := by
  intro j hj
  exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _

/-- Distinct axis selections really give distinct subspaces. -/
theorem coordinate_injective [Nontrivial K] : Function.Injective (coordinate (ι := ι) K) := by
  have he (J : Finset ι) (i : ι) : Pi.single i (1 : K) ∈ coordinate K J ↔ i ∈ J := by
    refine ⟨fun h ↦ ?_, single_mem K J⟩
    by_contra hn
    have := h i hn
    simp at this
  intro J L h
  ext i
  rw [← he J, ← he L, h]

variable {K}

/-- Any linear subspace containing all the designated unit vectors and
vanishing on every other coordinate is the requested coordinate space. -/
theorem identify {J : Finset ι} {H : Submodule K (ι → K)}
    (ht : ∀ i ∈ J, Pi.single i (1 : K) ∈ H)
    (hs : ∀ i, i ∉ J → ∀ x ∈ H, x i = 0) :
    H = coordinate K J := by
  apply le_antisymm
  · intro x hx i hi
    exact hs i hi x hx
  · intro x hx
    have he : (∑ i ∈ J, x i • (Pi.single i (1 : K) : ι → K)) = x := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        simp [hx i hi]
    rw [← he]
    exact H.sum_mem fun i hi ↦ H.smul_mem (x i) (ht i hi)
end Coordinates


section Selection
variable [Fintype Ω] [DecidableEq ι] [Fintype ι] [DecidableEq B] [Fintype B]
variable {K : Type*} [Semiring K]

/-- Every cycle image has vanishing i-th coordinate. -/
def suppress (H : Ω → Submodule K (ι → K)) (i : ι) : Set Ω :=
  {w | ∀ x ∈ H w, x i = 0}

/-- Geometric and probabilistic interface for the proof.
Tube success yields pure basis vectors and is readable after revealing r.
The seam film bound applies under every revelation to the omitted axes.
An atom of zero weight satisfies the unnormalized lower bound automatically. -/
structure Selection (p : Ω → ℝ) (r : Ω → B) (J : Finset ι) (T : ι → Set Ω)
    (H : Ω → Submodule K (ι → K)) (c : ℝ) : Prop where
  pos : 0 ≤ c
  nonneg : ∀ w, 0 ≤ p w
  normalized : mass p Set.univ = 1
  tubes : Associated p T
  tube_lower : ∀ i ∈ J, c ≤ mass p (T i)
  pure : ∀ i ∈ J, ∀ w ∈ T i, Pi.single i (1 : K) ∈ H w
  readable : ∀ i ∈ J, ∀ w z, r w = r z → w ∈ T i → z ∈ T i
  conditional : ∀ b, Associated (atom p r b) (suppress H)
  film_lower : ∀ b i, i ∉ J →
    c * mass (atom p r b) Set.univ ≤ mass (atom p r b) (suppress H i)

/-- The selected and omitted axes together contribute exactly one factor
per coordinate, even when the tubes overlap and the film events correlate. -/
theorem selection_lower {p : Ω → ℝ} {r : Ω → B} {J : Finset ι} {T : ι → Set Ω}
    {H : Ω → Submodule K (ι → K)} {c : ℝ} (h : Selection p r J T H c) :
    c ^ Fintype.card ι ≤ mass p {w | H w = coordinate K J} := by
  have ht : c ^ J.card ≤ mass p (joint T J) := by
    have hu := joint_lower h.pos h.nonneg h.tubes J (by
      intro i hi
      rw [h.normalized, mul_one]
      exact h.tube_lower i hi)
    rwa [h.normalized, mul_one] at hu
  have hs : c ^ (Jᶜ.card) * mass p (joint T J) ≤
      mass p (joint T J ∩ joint (suppress H) Jᶜ) := by
    apply revealed_lower (r := r) h.nonneg (pow_nonneg h.pos _)
    · intro w z hw hz i hi
      exact h.readable i hi w z hw (hz i hi)
    · intro b
      exact joint_lower h.pos (atom_nonneg h.nonneg r b) (h.conditional b) Jᶜ
        fun i hi ↦ h.film_lower b i (Finset.mem_compl.mp hi)
  have he : joint T J ∩ joint (suppress H) Jᶜ ⊆ {w | H w = coordinate K J} := by
    intro w hw
    exact identify (fun i hi ↦ h.pure i hi w (hw.1 i hi))
      (fun i hi ↦ hw.2 i (Finset.mem_compl.mpr hi))
  rw [← Finset.card_add_card_compl J, pow_add, mul_comm]
  exact ((mul_le_mul_of_nonneg_left ht (pow_nonneg h.pos _)).trans hs).trans
    (mass_mono h.nonneg he)

/-- Three-dimensional mod-two specialization. -/
theorem cubic_lower {p : Ω → ℝ} {r : Ω → B} {J : Finset (Fin 3)}
    {T : Fin 3 → Set Ω} {H : Ω → Submodule (ZMod 2) (Fin 3 → ZMod 2)}
    {c : ℝ} (h : Selection p r J T H c) :
    c ^ 3 ≤ mass p {w | H w = coordinate (ZMod 2) J} := by
  simpa only [Fintype.card_fin] using selection_lower h

theorem eight_choices : Fintype.card (Finset (Fin 3)) = 8 := by
  rw [Fintype.card_finset, Fintype.card_fin]
  decide

/-- The selected subspaces are eight distinct subspaces of the three-torus
homology. This statement does not enumerate all its linear subspaces. -/
theorem eight_distinct :
    (Finset.univ.image (coordinate (ι := Fin 3) (ZMod 2))).card = 8 := by
  rw [Finset.card_image_of_injective _ (coordinate_injective _), Finset.card_univ,
    eight_choices]
end Selection

end
end Winding.Homology
