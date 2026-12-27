# Lean proof map

**Scope.** This project contains concrete finite identities and deductions from explicitly parameterized estimates. The latter are theorems with hypotheses. No declaration asserts without proof that the critical infinite-lattice law supplies those hypotheses. The project is a partial formalization of the manuscript.

## Rebuild

With Elan, Lean 4.29.0, Git and network access to the pinned dependencies, run the following in this directory.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run Replay.lean
~~~

The main import is [Winding](Winding.lean). The toolchain is pinned in [lean-toolchain](lean-toolchain) and the mathlib revision in [lake-manifest.json](lake-manifest.json). The local tests used the installed toolchain and a cache matching all nine pinned package commits. Neither generated objects nor dependencies are in the archive.

[Audit.lean](Audit.lean) walks dependencies of all project declarations, including generated auxiliaries. It fails on axioms other than propext, Classical.choice and Quot.sound. [Replay.lean](Replay.lean) imports the project, isolates the external imports and rechecks safe, nonpartial declarations in the kernel. Replay counts the root import module as well. See the [audit](../Checks/Audit.log) and [replay](../Checks/Replay.log). Counts include generated declarations and are not counts of mathematical results.

## Entry points

The module names are under Winding. For example, the full name of the first ratio result is Winding.Twist.twist_ratio. The files Comparison and Depth use the Boundary namespace.

| Paper | Formal results | Hypotheses and scope |
|---|---|---|
| Equation (1), Section 2 | [Twist](Winding/Twist.lean) — consistent_iff, count, restricted, partition, twist_ratio | Arbitrary finite edge-labelled multigraph. Compatibility around closed walks is equivalent to existence of a spin assignment. Counts use the quotient by open connectivity. The seam's identification with first homological winding is geometric. |
| Section 4, Equation (9) | [Cylinder](Winding/Cylinder.lean) — periodic_trace, antiperiodic_trace, reversal_commutes, kernel_positive_definite, Perron.stationary_ratio | A concrete Ising spin layer with finitely many transverse edges. The matrix proof includes strict positivity of the quadratic form for positive coupling. The stochastic identities take a positive normalized Perron pair as data. |
| Theorem 1 and Lemmas 6–7 | [Transfer](Winding/Transfer.lean) — minorization, gap_explicit, long_cylinder, square_lower, wide_cylinder, highest_is_odd | Explicit spectral coordinates, time-W comparison and two projected blocks. The wide case takes the two FK comparisons and film bound. The monotone eigenfunction construction uses spectral decomposition and monotonicity of the kernel. |
| Corollary 8 | [Magnetization](Winding/Magnetization.lean) — overlap, connected_expansion, inverse_length_kernel | Positive associated layer law, an increasing top nonconstant eigenfunction and a kernel expansion. The projection is proved nonzero, giving the fixed-width logarithmic limit. |
| Corollary 9 | [Homology](Winding/Homology.lean) — selection_lower, cubic_lower, eight_distinct | Finite probability law and random subspace, measurable tube witnesses, per-axis lower bounds and association inequalities before and after revelation. No independence is required. |
| Theorem 2 and Lemma 5 | [Film](Winding/Film.lean) — contact_lower, terminal_cost, patch_step, patch_telescope, dyadic_cost, film_from_covers | Contact from the moment and coloring identities, terminal cost, mixture bounds, patch telescoping, dyadic summation, common-multiple limit and uniform error. Inputs include tiling monotonicity, coarse upper bounds, a positive witness and actual patch cover data. |
| Theorem 10 | [Boundary](Winding/Boundary.lean) — minimum, worst_value, four_rows, leading_costs | Antitone conditional no-odd probabilities strictly between zero and one. Optimizes all ten labelled restrictions and gives both leading coefficients. |
| Theorem 10 | [Comparison](Winding/Comparison.lean) — trimmed, Geometry.inputs, Geometry.costs | Converts periodic and free film estimates, the row quotient, the marginal comparison and a corridor lower bound into the two leading-cost estimates. Lengths are normalized by the film thickness. |
| Theorem 10 | [Depth](Winding/Depth.lean) — quadratic_cost, bounded_iff, sublinear_iff, depth_iff | Absorbs the linear error and proves the sequence thresholds from two-sided cost estimates. The argument works along nonmonotone widths. |
| Appendix A.2 | [Separator](Winding/Separator.lean) — cut_disconnects, cost_monotone, complementary, optimizer_entropy, pin_bound | Verifies the sign cut, interpolation, tilt entropy and pin-cost deduction from explicit variational, derivative, covariance and component bounds. |
| Appendix A.3–A.5 | [Shell](Winding/Shell.lean) — patch_tilt_sum, normalized_cross, common_shell, logarithmic_rate, wired, centered_odds, arbitrary_odds, chain_comparison | Finite probability arguments for the moment comparison, cross-shell estimates, simultaneous choice of a separator, tilt, wired-terminal and assignment bounds. The stated inputs include domination, fourth moments, separation and ferromagnetic comparisons. |
| Appendix A.6 | [Block](Winding/Block.lean) — free_pair, free_cross, free_blocks | Pair and block estimates from conditional mixtures, a uniform mean bound, covariance domination and susceptibility bounds. |

## Where the formalization ends

The concrete graph and cylinder calculations and the later abstract reductions are separate. A complete formalization would need identifications of the concrete lattice models with each abstract set of hypotheses, including probability measures and infinite-volume limits, the full spectral data, FK association and conditioning, lattice geometry and covers, the cited critical estimates, and the variational inputs. The appendix cites an upstream Lean project for two scale estimates. That project is neither a dependency in the manifest nor part of this kernel replay.
