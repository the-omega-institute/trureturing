using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence;

internal sealed class QuantumRelativeEntropyDefectCompositionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantum relative-entropy loss telescopes along composable matrix channels.",
        H("Quantum Relative-Entropy Defect Composition"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quantum-relative-entropy-defect-composition"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition."
                        + "relative_entropy_defect_composition"),
                H("Quantum relative-entropy defects form an additive channel chain"),
                StatementSource.FromAuthor(TheoremFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The states are positive finite complex matrices of trace one. The "
                            + "channels are completely positive complex-linear maps that preserve "
                            + "the trace, and composition is constructed in that channel class.")),
                    Paragraph(Text(
                        "Relative entropy is the real trace expression Re Tr(rho (log rho - "
                            + "log sigma)), using the pinned continuous-functional-calculus "
                            + "matrix logarithm. The defect is its value before the channel minus "
                            + "its value after the channel.")),
                    Paragraph(Text(
                        "Expanding the three defects cancels the intermediate matrix-state "
                            + "relative entropy and gives the displayed identity.")),
                    Paragraph(Text(
                        "For canonical finite CPTP channels C1:A->B and C2:B->C, use "
                            + "LegacyRelativeEntropyBoundary to convert the same channels and the "
                            + "same input pair rho,sigma to the legacy structures. Its adapters preserve "
                            + "matrix action, channel composition and the intermediate pair C1(rho),C1(sigma). "
                            + "legacy_quantumRelativeEntropy_eq_finite_branch identifies the scalar with "
                            + "the canonical finite trace-log branch. When SupportContained holds for "
                            + "the input, intermediate and final pairs, "
                            + "SupportAwareRelativeEntropy.extendedQuantumRelativeEntropy_eq_coe_of_support "
                            + "identifies each scalar with its finite Umegaki relative entropy. The "
                            + "existing telescope therefore gives ell_(C2 comp C1)(rho,sigma) = "
                            + "ell_C1(rho,sigma) + ell_C2(C1(rho),C1(sigma)), where each ell is the "
                            + "input relative entropy minus its channel-output relative entropy. "
                            + "CanonicalChannelDPI.extended_quantum_relative_entropy_channel_dpi, applied "
                            + "to C1 on the input pair and C2 on that same intermediate pair, makes "
                            + "both losses nonnegative. Density trace one supplies any needed Nonempty "
                            + "instance. All three relative entropies are finite; this argument makes "
                            + "no subtraction of infinite values. A complete classical specialization "
                            + "still requires an actual arbitrary finite rectangular stochastic-channel "
                            + "realization as canonical CPTP maps and the diagonal KL identification, "
                            + "including its zero and support conventions. Those bridges are not proved "
                            + "here. This entropy balance specifies no effective dynamics; its right "
                            + "side cannot replace a dynamic residual estimate."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Four-basis entropy equality in dimension four"), Blocks(
                Paragraph(Text(
                    "In Scacchetti's independent-angle family take M=J or K "
                    + "and let h_B be the Shannon entropy in bits of the "
                    + "measurement in basis B. The four-basis minimum for "
                    + "I,F,H,M equals four exactly when at least one of "
                    + "the following holds. Both M-edges are closed. Both "
                    + "H-edges are closed and x=π/2 modulo π. Some vertex has "
                    + "its H-edge and its M-edge closed. A closed edge has "
                    + "angle zero modulo π. This answers the necessity "
                    + "question in Section 8 for Proposition 4.1 of "),
                    Ref("D5/L/Divergence/scacchetti2026fourbasis"), Text(".")),
                Paragraph(Text(
                    "For either unbiased pair (A,B)=(I,M),(F,H), let "
                    + "Δ denote rank-one basis pinching. Then Δ_BΔ_Aρ=I/4. "
                    + "The relative-entropy defect of Δ_B on (ρ,Δ_Aρ) is "
                    + "h_A+h_B−2−S(ρ). Indeed D(ρ‖Δ_Aρ)=h_A−S(ρ) and "
                    + "D(Δ_Bρ‖I/4)=2−h_B. Positivity puts any zero-probability "
                    + "basis vector in the kernel of ρ, so the former "
                    + "trace uses its supported logarithm. Adding the two "
                    + "nonnegative defects gives the bound 4+2S(ρ). "
                    + "A state at four bits is pure and saturates both "
                    + "two-basis inequalities.")),
                Paragraph(Text(
                    "The Shannon specialization of Abdelkhalek et al., "
                    + "Theorem IV.1, gives flat distributions on the supports "
                    + "of each saturated unbiased pair, whose support "
                    + "sizes multiply to four. If the I-support has size "
                    + "one, both F and H are flat on all four outcomes, "
                    + "precluding their pair equality. If it has size "
                    + "four, the state is an M-column. In the vertex frame "
                    + "such a column has at most two nonzero coordinates "
                    + "with purely imaginary ratio when both are nonzero. "
                    + "The first row of 2F*V has real entries of modulus one, "
                    + "so its outcome probability is 1/4. Flatness forces "
                    + "F-support four and H-support one. The column is "
                    + "shared by H and M, hence is their common vertex "
                    + "with both incident edges closed.")),
                Paragraph(Text(
                    "When the I-support has size two, write the ray as "
                    + "(eᵢ+ωeⱼ)/√2 with |ω|=1. Since F and H are unbiased "
                    + "with I, each of their probabilities is at most "
                    + "1/2. Flatness and the support product force two "
                    + "outcomes in each. The first F column in the original "
                    + "basis is all ones divided by two. Its probability "
                    + "|1+ω|²/8 is either 0 or 1/2, forcing ω=−1 or +1. "
                    + "The real Hadamard vertex matrix V maps such rays "
                    + "to signed midpoints of the six tetrahedron edges.")),
                Paragraph(Text(
                    "For either real sign, the midpoint has I-entropy one. "
                    + "In the edge's own matching its entropy stays one "
                    + "under the rotation generated by the swap of its "
                    + "endpoints. In a different matching its two endpoints "
                    + "are in different edge planes with mass 1/2 each, "
                    + "so its entropy is one exactly when both of those "
                    + "edges are closed. Rows of 2F*V give probabilities "
                    + "{0,0,1/2,1/2} on H-midpoints, and "
                    + "{0,1/2,(1+sin x)/4,(1−sin x)/4} on the other "
                    + "four edges up to order. Thus F has entropy one on "
                    + "the other edges exactly for x=π/2 modulo π.")),
                Paragraph(Text(
                    "Consequently all equality rays are the listed common "
                    + "vertices, the two signed midpoints on each H-edge "
                    + "when both M-edges close, the two on each M-edge when "
                    + "both H-edges close and x=π/2 modulo π, and the two "
                    + "on each edge of the remaining matching when both H "
                    + "and both M edges close and x=π/2 modulo π. These "
                    + "rays attain four by the same probability calculation. "
                    + "Continuity on the compact unit sphere gives a strict "
                    + "gap at each parameter outside the three conditions. "
                    + "The separate IFJK conjecture still has its own "
                    + "parameter and measurement problem.")))),
            new DocumentBlock.Section(H("Finite-region entropy bounds on CFT free energy"), Blocks(
                Paragraph(Text(
                    "Consider a rotationally invariant Gibbs state ρ at inverse temperature β "
                    + "on the unit spatial sphere and a pure rotationally invariant vacuum σ. "
                    + "Write U = Eβ−E₀ for excess energy and L = log Tr exp(−β(H−E₀)) for "
                    + "the logarithm of the vacuum-normalized partition function. "
                    + "The Gibbs identity is S_th = L+βU. Assume that the paired regional "
                    + "entropy differences and relative entropies exist with a common "
                    + "regulator or as continuum limits preserving inclusion and complement "
                    + "identities. The conformal cap modular Hamiltonian uses the same "
                    + "physical energy charge H.")),
                Paragraph(Text(
                    "For odd n ≥ 3 split the sphere into n equal azimuthal lunes, and "
                    + "put h=π/n. The dihedral residual is "
                    + "rₙ = n[Sρ(L₊)−Sρ(L₋)]−S_th, where the two centered lunes "
                    + "have openings π±h and are complementary up to rotation. "
                    + "The larger lune L₊ lies inside the centered cap C₊ of polar "
                    + "radius π/2+h/2. If x₁ is the coordinate along the cap axis and "
                    + "x₂ is the other coordinate in the azimuthal plane, then the "
                    + "lune satisfies x₁ ≥ −|x₂|tan(h/2). Since x₁²+x₂² ≤ 1, "
                    + "this implies x₁ ≥ −sin(h/2). The concentric cap C₋ of radius "
                    + "π/2−h/2 is nested inside C₊ and complements it up to rotation.")),
                Paragraph(Text(
                    "For a purifier R put J(A)=Sρ(A)−Sρ(Aᶜ)=I(R:A)−S(R). "
                    + "By the mutual information chain rule, "
                    + "Qₙ = J(C₊)−J(L₊) = I(R:C₊∖L₊ | L₊) ≥ 0. "
                    + "Relative entropy monotonicity also gives Pₙ ≥ 0, where "
                    + "Pₙ = D(ρ_C₊‖σ_C₊)−D(ρ_C₋‖σ_C₋). Since the vacuum "
                    + "cap entropies agree by purity and rotation, J(C₊) equals "
                    + "the difference of the two excess modular expectations minus Pₙ.")),
                Paragraph(Text(
                    "The full vacuum cap modular Hamiltonian on the unit sphere, "
                    + "up to constants, integrates the energy density against "
                    + "2π(cos θ−cos θ₊)/sin θ₊, where θ₊=π/2+h/2 and θ is measured "
                    + "from the cap center. Its excess expectation is 2π tan(h/2)U "
                    + "because the excess energy density is uniform and cos θ has "
                    + "zero spherical average. A surviving state-dependent boundary "
                    + "term, when present, enters as an additional modular contribution. "
                    + "With the stated conformal generator identity the exact finite "
                    + "balance is L+(β−Bₙ)U+n(Pₙ+Qₙ)=−rₙ, where "
                    + "Bₙ=2πn tan(π/(2n)).")),
                Paragraph(Text(
                    "A certified lower bound rₙ ≥ −ε gives L+(β−Bₙ)U ≤ ε. "
                    + "If β ≥ Bₙ, then L ≤ ε and the number of excited levels "
                    + "within a gap E is at most exp(βE)(exp(ε)−1), counting multiplicity. "
                    + "A measured cap and lune entropy contrast gives Qₙ directly and "
                    + "reduces the error allowance by nQₙ. The threshold Bₙ tends downward "
                    + "to π². This agrees in two dimensions with the limiting lune "
                    + "coefficient and leaves a gap in higher dimensions, where "
                    + "Grimaldi's leading-order coefficient is π Vol(S^(d−1))/Vol(S^(d−2)). "
                    + "Finite-region certification in that gap requires uniform control "
                    + "of the finite lune modular contrast or of the two displayed losses.")))),
            new DocumentBlock.Section(H("Sharp stability of free Dirac interface transmission"), Blocks(
                Paragraph(Text(
                    "Gramaglia et al. relate vacuum null entropy curvature "
                    + "to energy transmission and ask what structure accompanies "
                    + "saturation. In the finite-channel free massless Dirac "
                    + "junction with constant unitary scattering, let t be "
                    + "the left-to-right block and T=t*T. The eigenchannel "
                    + "entropy formula of Capizzi, Murciano and Calabrese "
                    + "gives c_eff=Tr f(T), with c_LR=Tr T from the cross "
                    + "stress-tensor two-point function. Each channel enters "
                    + "the Wick contraction with weight |tᵢⱼ|². A perfectly "
                    + "transmitted Dirac channel has central charge one.")),
                Paragraph(Text(
                    "For an eigenvalue s of T put "
                    + "f(s)=(12/π²)∫₀^∞ H(s sech² x) dx, where "
                    + "H(q)=h((1−√(1−q))/2) and h is binary entropy "
                    + "in nats. This is the single-channel formula with "
                    + "transmission amplitude √s. It has f(0)=0 and f(1)=1. "
                    + "At s=1 the integrand H(sech² x) is "
                    + "log(1+e^(−2x))+2x/(1+e^(2x)). Each term integrates "
                    + "to π²/24 by the alternating square-reciprocal series.")),
                Paragraph(Text(
                    "For r=√(1−q), H′(q)=atanh(r)/(2r) and "
                    + "−H″(q)=[r/(1−r²)−atanh(r)]/(4r³). The latter "
                    + "equals Σₖ≥₁ k(1−q)^(k−1)/(2(2k+1)), which decreases "
                    + "with q. Hence f″ increases. Differentiation locally "
                    + "away from s=0 is dominated by the exponential tail "
                    + "of sech² x, using H′(q)=O(1+|log q|) and "
                    + "H″(q)=O(1/q) as q tends to zero.")),
                Paragraph(Text(
                    "The divided difference f[0,s,1] is increasing in s. "
                    + "For a>0 use the integral of f″ over the standard "
                    + "two-simplex evaluated at barycentric combinations "
                    + "of a,s,1, then let a decrease to zero. Thus "
                    + "(f(s)−s)/(s(1−s)) decreases to 1−f′(1−). At s=1 "
                    + "substituting r=tanh x gives "
                    + "f′(1−)=(12/π²)∫₀^∞ x/sinh(2x) dx=3/4. "
                    + "The positive exponential expansion of 1/sinh and "
                    + "the odd reciprocal-square series give π²/16 for "
                    + "that integral. Brehm gives the same endpoint slope "
                    + "from the near-transparent expansion.")),
                Paragraph(Text(
                    "Summing over channels proves "
                    + "c_eff−c_LR≥Tr[T(1−T)]/4. Hermitian unitary "
                    + "two-channel scatterers with entries √(1−s), √s, "
                    + "√s and −√(1−s) realize s increasing to one, so "
                    + "the constant is optimal. If P is the spectral "
                    + "projection onto s≥1/2, then "
                    + "‖T−P‖²_HS≤4(c_eff−c_LR). The endpoint classification "
                    + "therefore has a quantitative stability statement "
                    + "within the free-field scattering model.")))),
            new DocumentBlock.Section(H("Continuum recovery from nested matrix observations"), Blocks(
                Paragraph(Text(
                    "Let Aₙ, Bₙ and Cₙ be increasing unital matrix factors "
                    + "in one representation, commuting across families. "
                    + "Write Mₙ=Aₙ∨Bₙ∨Cₙ and Nₙ=Aₙ∨Bₙ. Multiplication "
                    + "identifies each with its finite tensor product, "
                    + "because a unital homomorphism from a matrix factor "
                    + "is injective. Let M, N, A, B and BC be the von "
                    + "Neumann closures of the corresponding local unions. "
                    + "For a faithful normal state ω on M, suppose "
                    + "liminfₙ I(Aₙ:Cₙ|Bₙ)=0 with entropies in nats. Then there exists a normal "
                    + "unital completely positive R:M→N with ω∘R=ω, "
                    + "fixing A pointwise and taking BC into B.")),
                Paragraph(Text(
                    "Use a subsequence of vanishing conditional mutual "
                    + "information. Finite recoverability gives maps "
                    + "Rₙ=id_Aₙ⊗rₙ from Mₙ into Nₙ with "
                    + "‖ω−ω∘Rₙ‖ on Mₙ tending to zero. On the local union "
                    + "each Rₙ(x) is eventually defined and bounded by "
                    + "‖x‖. Take a cluster subnet in the product of these "
                    + "ultraweakly compact balls. Each fixed matrix of "
                    + "inputs belongs eventually to a common local algebra, "
                    + "so linearity and complete positivity pass to the "
                    + "limit. Normality of ω passes the state identity. "
                    + "Local A-linearity and the B-valued restriction "
                    + "pass by separate ultraweak continuity.")),
                Paragraph(Text(
                    "Extend first by norm continuity to the C*-closure "
                    + "of the local union. In the faithful normal GNS "
                    + "representation with vector Ω, Schwarz gives "
                    + "‖R(x)Ω‖≤‖xΩ‖ and the same for adjoints. On bounded "
                    + "sets these seminorms control strong-star convergence "
                    + "because the vector is cyclic for the commutant. "
                    + "Kaplansky density therefore extends R and all its "
                    + "matrix amplifications to M by bounded strong-star "
                    + "limits. State preservation holds on M. If positive "
                    + "xᵢ increase to x, sup R(xᵢ)≤R(x), with equal "
                    + "ω-expectation by state preservation and normality "
                    + "of ω. Faithfulness gives equality and normality "
                    + "of R. The locality identities extend by normality.")),
                Paragraph(Text(
                    "A cyclic spectator gives a positive obstruction. "
                    + "Suppose N is proper in M and the state vector Ω is "
                    + "cyclic for A and separating for M. Choose a local "
                    + "contraction x outside N. The image of the unit "
                    + "ball of N under y↦yΩ is weakly compact and convex, "
                    + "so it has positive distance d from xΩ by separation "
                    + "of Ω. A unit vector supporting the nearest point "
                    + "has inner product at least d with xΩ−yΩ in real "
                    + "part. Approximate it within d/4 by kΩ for a local "
                    + "k∈A, using cyclicity and local strong density. "
                    + "Every unital completely positive R into N fixing "
                    + "k and its local algebra then has "
                    + "Re ω(k*(x−R(x)))≥d/2. The multiplicative domain "
                    + "identifies this with a state reconstruction error "
                    + "on k*x, so the error norm is at least d/(2‖k‖).")),
                Paragraph(Text(
                    "The same local witness applies to every sufficiently "
                    + "large cutoff map fixing Aₙ. The fidelity inequality "
                    + "for finite recoverability then gives "
                    + "I(Aₙ:Cₙ|Bₙ)≥−log(1−c²/4) for a fixed "
                    + "0<c<2 below that witness bound. For a CFT interface "
                    + "the geometric entropy defect must be identified "
                    + "with a compatible algebraic cutoff. The choice of "
                    + "the spectator matters because fixing a cyclic local "
                    + "algebra conflicts with zero recovery error in a "
                    + "proper inclusion.")))),
            new DocumentBlock.Section(H("Equal static entropies with different vacuum weights"), Blocks(
                Paragraph(Text(
                    "Even same-dimensional Gibbs models at a fixed β can have identical "
                    + "entropy on every union of independent sites and arbitrarily different L. "
                    + "Choose integers M and D with D much larger than M. On D+1 local levels "
                    + "use a distribution A with mass 1−δ split between one ground level "
                    + "of relative weight two and M excited levels of weight one. "
                    + "Distribute tail mass δ uniformly over the remaining D−M levels. "
                    + "Its ground probability is 2(1−δ)/(M+2), and its entropy is "
                    + "s = H₂(δ)+(1−δ)[log(M+2)−2 log(2)/(M+2)]+δ log(D−M). "
                    + "Take δ=(log D)⁻² for sufficiently large D, so the ground level "
                    + "is unique and s stays bounded as D grows at fixed M.")),
                Paragraph(Text(
                    "Fix η∈(0,1/2). On the same local space, distribution B assigns "
                    + "probability 1−q to its ground and q/D to each excited level. "
                    + "For D large, H₂(η)+η log D exceeds s. The function "
                    + "H₂(q)+q log D increases strictly on [0,η] from zero. "
                    + "Choose the unique q there giving entropy s. Each positive "
                    + "distribution is Gibbs for gaps β⁻¹ log(p_ground/p_i), with "
                    + "a unique pure ground. Then L_A=log((M+2)/(2(1−δ))) and "
                    + "L_B=−log(1−q)≤−log(1−η), so their difference is unbounded as M grows.")),
                Paragraph(Text(
                    "Replicate each local model independently over a finite partition. "
                    + "All regional and global entropies agree at the selected temperature. "
                    + "All dihedral residuals vanish at every temperature because each "
                    + "entropy is additive across atoms. The entropy vectors are graph "
                    + "cut vectors with one edge from each atom to the purifier, weighted "
                    + "by the atom entropy. These models use a finite product Hamiltonian. "
                    + "The conformal modular relation supplies the energy information "
                    + "needed for the preceding certificate.")))),
            new DocumentBlock.Section(H("Improved finite-lune certificate from null modular data"), Blocks(
                Paragraph(Text(
                    "In spacetime dimension d≥3 on the unit cylinder, assume "
                    + "the vacuum null-cone modular formula of Casini, Testé and "
                    + "Torroba and the same entropy and causal-inclusion hypotheses "
                    + "as in the finite-region certificate. Put δ=π/(2n) for "
                    + "odd n≥3. In spherical coordinates x=(x₁,x_perp), the "
                    + "larger lune consists of x₁≥−tan(δ)|x₂| at time zero. "
                    + "Put a=π/2+δ. The past apex at the north pole and at "
                    + "time −a generates the future null graph with points "
                    + "(−a+r, cos r, sin r·u), where u is an equatorial unit "
                    + "direction and 0≤r≤π. The lune lies on or to the future "
                    + "of this graph since x₁≥−sin δ.")),
                Paragraph(Text(
                    "Cut the graph at r=l(u), where cot l=−γ and "
                    + "γ=(tan δ)(1+|u₂|)/2. A graph point at r≤a "
                    + "lies in the causal past of x in the lune precisely "
                    + "when (x₁+sin δ) cos r ≥ (cos δ−u·x_perp) sin r. "
                    + "The lune is the union of two hemispheres with normals "
                    + "(cos δ, ±sin δ·e₂). The vector (−γ,u) lies outside "
                    + "both hemispheres because γ≥tan δ |u₂|. The larger "
                    + "maximum of its pairing with unit vectors in the two "
                    + "hemispheres is the projection norm "
                    + "√(1+γ²−(γ cos δ−|u₂| sin δ)²)=cos δ+γ sin δ. "
                    + "The causal inequality therefore gives r≤l(u) whenever "
                    + "x₁+sin δ>0. At equality x is a tangency point and its "
                    + "generator has l(u)=a. Thus the whole past intersection "
                    + "with the null graph lies inside the cut portion C. "
                    + "Every past-inextendible causal curve through a lune "
                    + "point crosses the graph, giving inclusion of the lune "
                    + "in the causal domain of C. Smooth upper approximations "
                    + "to γ enlarge C and approach the same energy bound.")),
                Paragraph(Text(
                    "Each cut l≥π/2 contains the round hemisphere diamond H "
                    + "based at the same apex. Rotations preserve the Gibbs "
                    + "state and vacuum and take H to its complement. "
                    + "Relative entropy monotonicity gives D_C≥D_H=D_(Hᶜ)≥D_(Cᶜ). "
                    + "The purifier information J increases under causal inclusion. "
                    + "Vacuum purity and the relative entropy identities then "
                    + "bound the lune's J by the excess expectation of the "
                    + "full modular generator of C.")),
                Paragraph(Text(
                    "On the cylinder the vacuum modular weight for a null cut "
                    + "is w_l(r)=sin r sin(l−r)/sin l with area measure "
                    + "sin^(d−2)r. In a flat conformal chart shifted in time "
                    + "by α, the affine radius on the cone is "
                    + "λ(r)=[tan(r−α/2)+tan(α/2)]/2. The conformal factor "
                    + "Ω=2cos(r−α/2)cos(α/2) gives λΩ=sin r. "
                    + "The local flat weight λ(1−λ/λ(l)) times dr/dλ "
                    + "is exactly w_l(r). The complementary past cone uses "
                    + "r′=π−r and l′=π−l, which change the weight's sign. "
                    + "Subtracting the two local generators thus extends "
                    + "the signed cylinder weight over the whole graph.")),
                Paragraph(Text(
                    "The stress tensor difference is stationary and isotropic. "
                    + "Its null component is d/(d−1) times the energy density "
                    + "U/Vol(S^(d−1)). Expand w_l(r) as sin r cos r−cot l sin²r. "
                    + "The first term integrates to zero, and the sine-power "
                    + "integral ratio (d−1)/d cancels the null pressure factor. "
                    + "The total modular expectation is −2πU times the angular "
                    + "mean of cot l. With "
                    + "η_d=E|u₂|=Vol(S^(d−1))/(π Vol(S^(d−2))), "
                    + "this gives πU tan δ (1+η_d). The common regulator "
                    + "or algebraic formulation must preserve the regional "
                    + "inclusions, vacuum modular differences and purifier information.")),
                Paragraph(Text(
                    "The finite dihedral residual rₙ therefore gives "
                    + "L+(β−Bₙ)U≤−rₙ with Bₙ=π n tan(π/(2n))(1+η_d). "
                    + "Its limit is (π²+β*)/2, where β*=π²η_d is the "
                    + "infinitesimal coefficient. For d≥3 it strictly "
                    + "improves the round-cap coefficient at each finite n, "
                    + "giving finite certificates in the upper half of the "
                    + "previous temperature gap when the residual is controlled. "
                    + "The remaining lower half requires a tighter modular "
                    + "or entropy estimate.")))),
            new DocumentBlock.Section(H("Finite cyclic certificate on a spacelike slice"), Blocks(
                Paragraph(Text(
                    "A sharper finite coefficient is available when the "
                    + "dihedral entropy residual is measured on a particular "
                    + "spacelike Cauchy graph. Keep the same CFT hypotheses. "
                    + "Write ρ(x)=√(x₁²+x₂²), δ=π/(2n), and place the "
                    + "n equal azimuthal parties on the graph "
                    + "t=f(x)=δ−arcsin(sin δ·ρ(x)). The graph is invariant "
                    + "under azimuthal rotations. Where 0<ρ<1 the norm of "
                    + "its gradient is at most sin δ because "
                    + "‖∇ρ‖=√(1−ρ²). The global Lipschitz bound also holds "
                    + "at the endpoints by continuity. Since sin δ<1, the "
                    + "graph is spacelike and Cauchy.")),
                Paragraph(Text(
                    "Let B be the larger centered lune on the graph and "
                    + "let T=π/2+δ. Its interior is exactly the graph's "
                    + "intersection with the chronological past of (T,e₁). "
                    + "Indeed f(x)+dist(e₁,x)<T reduces to "
                    + "x₁>−sin δ·ρ(x), which is the azimuthal lune. "
                    + "On the past cone of (T,e₁), write t=T−r, "
                    + "x=(cos r,sin r·u). Solving for the graph "
                    + "intersection gives cot l(u)=−tan δ |u₂|.")),
                Paragraph(Text(
                    "The graph lune and the null segment have the same "
                    + "causal completion. Along any future causal curve, "
                    + "t−f increases strictly. A curve through the graph "
                    + "lune starts inside the past of the cone tip and "
                    + "exits that past after crossing the graph. Its "
                    + "crossing of the cone is in the tip segment. "
                    + "Conversely, a curve through the tip segment above "
                    + "the graph crosses the graph to its past while "
                    + "remaining in the tip's causal past. The crossings "
                    + "give equality of domains of dependence, using their "
                    + "interiors for the local algebras. For the nonsmooth "
                    + "cut, smooth lower and upper cut functions converging "
                    + "uniformly squeeze the excess full modular energy by "
                    + "full modular monotonicity and the null kernel. "
                    + "If the residual is given only on smooth graphs, "
                    + "its limit on this graph is a separate premise.")),
                Paragraph(Text(
                    "The smaller centered lune is nested in B and is "
                    + "a rotation of its complement. The relative entropy "
                    + "difference P=D_B−D_(Bᶜ) is therefore nonnegative. "
                    + "The full modular formula gives excess charge "
                    + "2πU tan δ·η_d. With the cyclic residual r_graph "
                    + "evaluated on this graph, the exact balance is "
                    + "L+(β−B_graph)U+nP=−r_graph with "
                    + "B_graph=2πn tan δ·η_d=β* tan δ/δ. "
                    + "The fixed-n coefficients decrease to β*. Every "
                    + "β>β* can therefore be covered by a finite graph "
                    + "certificate whose entropy residual is controlled. "
                    + "The graph residual is a separate observation from "
                    + "the one on the original equal-time slice.")))))));

    private static Formula TheoremFormula()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula c = F.Id("c");
        Formula carrier = Seq(Operatorname, Grp(F.Id("Type")));
        Formula stateA = Seq(
            Operatorname, Grp(F.Id("DensityState")), Open, a, Close);
        Formula channelAB = Seq(
            Operatorname, Grp(F.Id("QuantumChannel")), Open,
            a, Comma, Sp, b, Close);
        Formula channelBC = Seq(
            Operatorname, Grp(F.Id("QuantumChannel")), Open,
            b, Comma, Sp, c, Close);
        Formula composition = Seq(
            Operatorname, Grp(F.Id("comp")), Open,
            Psi, Comma, Sp, Phi, Close);
        Formula mappedRho = Seq(
            Operatorname, Grp(F.Id("mapState")), Open,
            Phi, Comma, Sp, Rho, Close);
        Formula mappedSigma = Seq(
            Operatorname, Grp(F.Id("mapState")), Open,
            Phi, Comma, Sp, SigmaLower, Close);
        Formula compositeDefect = Seq(
            Operatorname, Grp(F.Id("relativeEntropyDefect")), Open,
            composition, Comma, Sp, Rho, Comma, Sp, SigmaLower, Close);
        Formula firstDefect = Seq(
            Operatorname, Grp(F.Id("relativeEntropyDefect")), Open,
            Phi, Comma, Sp, Rho, Comma, Sp, SigmaLower, Close);
        Formula secondDefect = Seq(
            Operatorname, Grp(F.Id("relativeEntropyDefect")), Open,
            Psi, Comma, Sp, mappedRho, Comma, Sp, mappedSigma, Close);

        return Disp(Seq(
            Forall, Sp, a, Comma, Sp, b, Comma, Sp, c, Colon, Sp, carrier,
            Comma, Esc,
            OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, a, Close,
            CloseBracket, Comma, Sp,
            OpenBracket, Operatorname, Grp(F.Id("DecidableEq")), Open, a, Close,
            CloseBracket, Comma, Esc,
            OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, b, Close,
            CloseBracket, Comma, Sp,
            OpenBracket, Operatorname, Grp(F.Id("DecidableEq")), Open, b, Close,
            CloseBracket, Comma, Esc,
            OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, c, Close,
            CloseBracket, Comma, Sp,
            OpenBracket, Operatorname, Grp(F.Id("DecidableEq")), Open, c, Close,
            CloseBracket, Comma, Esc,
            Phi, Colon, Sp, channelAB, Comma, Sp,
            Psi, Colon, Sp, channelBC, Comma, Esc,
            Rho, Comma, Sp, SigmaLower, Colon, Sp, stateA, Comma, Esc,
            compositeDefect, Sp, Eq, Sp,
            firstDefect, Sp, Plus, Sp, secondDefect, Dot));
    }
}
