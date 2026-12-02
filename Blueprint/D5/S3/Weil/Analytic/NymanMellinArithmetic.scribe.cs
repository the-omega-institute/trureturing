using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanMellinArithmeticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mellin transform of the actual weighted Nyman synthesis",
        H("The arithmetic symbol on the critical line"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-mellin-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanMellinArithmetic.actual_mellin_limit"),
                H("Almost-everywhere identification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman"),
                    LibraryNoteRef.Create("D5/L/Analytic/burnol2003analyticestimate")),
                Blocks(
                    Paragraph(Text(
                        "For 0 < ε ≤ 1/4 and 0 ≤ k ≤ 1, "
                        + "put s₀(t) = 1/2 + it and s±(t) = s₀(t) + (k ± 1)ε. Apply the logarithmic half-density "
                        + "isometry to the weighted infinite synthesis and take its L² Fourier "
                        + "transform at −t/(2π). For almost every t this gives "
                        + "−ζ(s₋)/(s₋ ζ(s₊)).")),
                    Paragraph(Text(
                        "Báez–Duarte, §2.2, equations (2.6)–(2.7), gives the fractional-part "
                        + "Mellin calculation for sharp cutoffs at k = 0. Burnol, Theorem 4.1, "
                        + "identifies the k = 1 Mellin transform under square integrability, "
                        + "with his damping parameter equal to 2ε. The continuously reweighted "
                        + "Riesz identification uses the strong half-line convergence and "
                        + "the endpoint argument below.")),
                    Paragraph(Text(
                        "The Riesz cutoff estimate gives strong convergence on the positive "
                        + "half-line. The finite Mellin integrals give pointwise convergence "
                        + "on the Fourier side. The reciprocal-zeta estimate uses "),
                        Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                        Text(" for nonvanishing at s₊. A subsequence of the strong Fourier limit "
                            + "converges almost everywhere, where it agrees with the pointwise limit "
                            + "of the same finite transforms when Re s₊ < 1.")),
                    Paragraph(Text(
                        "At ε = 1/4 and k = 1 the endpoint half-line weights dominate the "
                        + "difference as k increases to one, giving strong L² convergence. "
                        + "On a Fourier subsequence the previously identified symbols converge "
                        + "to the boundary quotient for t ≠ 0. The single pole frequency is "
                        + "a Lebesgue null set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("arithmetic-residual-norm-sq"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq"),
                H("Squared norm of the arithmetic residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Adding the unit-interval indicator adds 1/s₀(t) to the symbol. "
                        + "Plancherel and the frequency substitution ξ = −t/(2π) express "
                        + "the squared half-line norm as the squared symbol integrated "
                        + "against dt/(2π). This holds over the same parameter range.")),
                    Paragraph(Text(
                        "The English and Chinese editions of Quantum Geometry discuss both "
                        + "identities in Appendix M, in the passage on continuous weights "
                        + "and recovery by multiplicity. The completion-factor comparison "
                        + "there uses the smaller damping range 0 < ε ≤ 1/8."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Analytic/NymanContinuousRieszRate")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Analytic/NymanMellinL2")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Analytic/NymanDampedMobiusRiesz")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Analytic/NymanCompletionFactorError")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Zeros/GRH"))
        ]));
}
