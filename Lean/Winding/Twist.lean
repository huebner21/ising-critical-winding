import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
The twist identity on arbitrary finite edge-labelled multigraphs.
A spin is a bit. A satisfied edge has target bit minus source bit equal
to its prescribed twist. The edge weight is 1 + v on satisfaction and 1
otherwise (the common Boltzmann prefactor is omitted).
-/

namespace Winding.Twist
noncomputable section
open Classical

variable {V E : Type} (src dst : E → V) (A : Finset E) (s : E → ZMod 2)

/-- An open walk in the unoriented graph, with accumulated sign in ℤ/2ℤ. -/
inductive Walk : V → V → ZMod 2 → Prop
  | nil (x : V) : Walk x x 0
  | bond (e : E) (h : e ∈ A) : Walk (src e) (dst e) (s e)
  | rev {x y t} : Walk x y t → Walk y x (-t)
  | join {x y z a b} : Walk x y a → Walk y z b → Walk x z (a+b)

def flat : Prop := ∀ x t, Walk src dst A s x x t → t = 0

def fits (u : V → ZMod 2) : Prop :=
  ∀ e ∈ A, u (dst e) - u (src e) = s e

def components : Setoid V where
  r x y := ∃ t, Walk src dst A s x y t
  iseqv := by
    refine ⟨fun x => ⟨0, .nil x⟩, ?_, ?_⟩
    · rintro x y ⟨t,h⟩
      exact ⟨-t, .rev h⟩
    · rintro x y z ⟨a,h⟩ ⟨b,k⟩
      exact ⟨a+b, .join h k⟩

theorem walk_eq {u : V → ZMod 2} (h : fits src dst A s u)
    {x y t} (w : Walk src dst A s x y t) : u y - u x = t := by
  induction w with
  | nil => exact sub_self _
  | bond e he => exact h e he
  | rev _ ih => rw [← ih]; abel
  | join _ _ ih ih' => rw [← ih, ← ih']; abel

theorem consistent_iff : (∃ u, fits src dst A s u) ↔ flat src dst A s := by
  constructor
  · rintro ⟨u,h⟩ x t w
    exact (walk_eq src dst A s h w).symm.trans (sub_self _)
  · intro h
    let C := components src dst A s
    let base (x : V) := (Quotient.mk C x).out
    have reach (x : V) : ∃ t, Walk src dst A s (base x) x t :=
      @Quotient.exact _ C (base x) x (Quotient.out_eq _)
    choose u hu using reach
    refine ⟨u, ?_⟩
    intro e he
    have ce : Quotient.mk C (src e) = Quotient.mk C (dst e) :=
      @Quotient.sound _ C _ _ ⟨s e, Walk.bond e he⟩
    have be : base (src e) = base (dst e) := congrArg Quotient.out ce
    have w := hu (src e)
    rw [be] at w
    have z := h _ _ ((w.join (.bond e he)).join (hu (dst e)).rev)
    have h' : u (src e) + s e = u (dst e) := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact z)
    rw [← h']
    abel

/-- All edge signs give the same *unsigned* components. -/
theorem forget_sign {x y t} (w : Walk src dst A s x y t) :
    Walk src dst A 0 x y 0 := by
  induction w with
  | nil x => exact .nil x
  | bond e he => exact .bond e he
  | rev _ ih => simpa using ih.rev
  | join _ _ h k => simpa using h.join k

abbrev CC := Quotient (components src dst A 0)

def coloring : (CC src dst A → ZMod 2) ≃ {u // fits src dst A 0 u} where
  toFun f := ⟨fun x => f (Quotient.mk _ x), by
    intro e he
    have edge : Quotient.mk (components src dst A 0) (src e) =
        Quotient.mk (components src dst A 0) (dst e) :=
      @Quotient.sound _ (components src dst A 0) _ _ ⟨0, Walk.bond e he⟩
    simp [edge]⟩
  invFun u := Quotient.lift u.val (by
    rintro x y ⟨t,w⟩
    exact (sub_eq_zero.mp (walk_eq src dst A 0 u.property
      (forget_sign src dst A 0 w))).symm)
  left_inv f := by funext q; induction q using Quotient.inductionOn; rfl
  right_inv u := by ext; rfl

def translate {u : V → ZMod 2} (hu : fits src dst A s u) :
    {v // fits src dst A 0 v} ≃ {v // fits src dst A s v} where
  toFun v := ⟨u + v.val, by
    intro e he
    have h : v.val (dst e) = v.val (src e) := sub_eq_zero.mp (v.property e he)
    simp only [Pi.add_apply, h, add_sub_add_right_eq_sub, hu e he]⟩
  invFun v := ⟨v.val - u, by
    intro e he
    change (v.val (dst e) - u (dst e)) - (v.val (src e) - u (src e)) = 0
    rw [show (v.val (dst e) - u (dst e)) - (v.val (src e) - u (src e)) =
      (v.val (dst e) - v.val (src e)) - (u (dst e) - u (src e)) by abel,
      v.property e he, hu e he, sub_self]⟩
  left_inv v := by apply Subtype.ext; change u + v.val - u = _; abel
  right_inv v := by apply Subtype.ext; change u + (v.val - u) = _; abel

variable [Fintype V]

instance finCC : Fintype (CC src dst A) :=
  Fintype.ofSurjective (Quotient.mk (components src dst A 0)) Quotient.mk_surjective

theorem count :
    Fintype.card {u // fits src dst A s u} =
    if flat src dst A s then 2 ^ Fintype.card (CC src dst A) else 0 := by
  split
  next h =>
    obtain ⟨u,hu⟩ := (consistent_iff src dst A s).mpr h
    rw [← Fintype.card_congr ((coloring src dst A).trans (translate src dst A s hu)),
        Fintype.card_fun, ZMod.card]
  next h =>
    have : IsEmpty {u // fits src dst A s u} :=
      ⟨fun x => h ((consistent_iff src dst A s).mp ⟨x.val,x.property⟩)⟩
    exact Fintype.card_eq_zero

/-- A fixed open-bond set after summing the spins. -/
theorem fixed_bonds (v : ℝ) :
    (∑ u : V → ZMod 2, ∏ e ∈ A, if u (dst e) - u (src e) = s e then v else 0) =
    if flat src dst A s then (2:ℝ) ^ Fintype.card (CC src dst A) * v ^ A.card
      else 0 := by
  calc
    _ = ∑ u : V → ZMod 2, (if fits src dst A s u then (1:ℝ) else 0) * v ^ A.card := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.prod_ite_zero, Finset.prod_const]
      by_cases h : fits src dst A s u
      · rw [if_pos h]; unfold fits at h; rw [if_pos h, one_mul]
      · rw [if_neg h]; unfold fits at h; rw [if_neg h, zero_mul]
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype, count]
      split <;> simp

/-- The identity permits *arbitrary* restrictions on the occupation set. -/
theorem restricted (v : ℝ) (allowed : Finset (Finset E)) :
    (∑ u : V → ZMod 2, ∑ B ∈ allowed,
      ∏ e ∈ B, if u (dst e) - u (src e) = s e then v else 0) =
    ∑ B ∈ allowed, if flat src dst B s then
      (2:ℝ) ^ Fintype.card (CC src dst B) * v ^ B.card else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun B _ => fixed_bonds src dst B s v)

/-- Exact partition identity including the Boltzmann prefactor. -/
theorem partition (K : ℝ) :
    (∑ u : V → ZMod 2, ∏ e ∈ A,
      Real.exp (if u (dst e) - u (src e) = s e then K else -K)) =
    Real.exp (-K) ^ A.card * ∑ B ∈ A.powerset, if flat src dst B s then
      (2:ℝ) ^ Fintype.card (CC src dst B) * (Real.exp (2*K)-1) ^ B.card else 0 := by
  rw [← restricted src dst s (Real.exp (2*K)-1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let f (e : E) := if u (dst e) - u (src e) = s e then Real.exp (2*K)-1 else 0
  have oneEdge (e : E) :
      Real.exp (if u (dst e) - u (src e) = s e then K else -K) =
        Real.exp (-K) * (1 + f e) := by
    unfold f
    split
    · rw [add_sub_cancel, ← Real.exp_add, show -K + 2 * K = K by ring]
    · simp
  simp_rw [oneEdge]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]

omit [Fintype V] in
theorem trivial_flat : flat src dst A 0 :=
  (consistent_iff src dst A 0).mp ⟨0, by intro e _; simp⟩

/-- Probabilistic normalization is valid for nonnegative activity. -/
theorem fk_weight_pos (v : ℝ) (hv : 0 ≤ v) :
    0 < ∑ B ∈ A.powerset, (2:ℝ) ^ Fintype.card (CC src dst B) * v ^ B.card := by
  apply Finset.sum_pos'
  · intro B _
    positivity
  · exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by
      rw [Finset.card_empty, pow_zero, mul_one]; positivity⟩

theorem twist_ratio (K : ℝ) :
    (∑ u : V → ZMod 2, ∏ e ∈ A,
      Real.exp (if u (dst e) - u (src e) = s e then K else -K)) /
    (∑ u : V → ZMod 2, ∏ e ∈ A,
      Real.exp (if u (dst e) - u (src e) = 0 then K else -K)) =
    (∑ B ∈ A.powerset, if flat src dst B s then
      (2:ℝ) ^ Fintype.card (CC src dst B) * (Real.exp (2*K)-1) ^ B.card else 0) /
    (∑ B ∈ A.powerset, (2:ℝ) ^ Fintype.card (CC src dst B) *
      (Real.exp (2*K)-1) ^ B.card) := by
  have h := partition src dst A 0 K
  simp only [Pi.zero_apply, trivial_flat, if_true] at h
  rw [partition, h, mul_div_mul_left _ _ (pow_ne_zero _ (Real.exp_pos _).ne')]

end
end Winding.Twist
