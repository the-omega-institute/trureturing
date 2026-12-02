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
                    + "needed for the preceding certificate.")))))));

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
