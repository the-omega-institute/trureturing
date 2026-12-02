using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class ActualShiftedXiEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Poisson energy of the shifted completed-zeta quotient",
        H("Two Poisson energy identities for shifted xi"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-xi-norm-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_scattering_norm_lt_one"),
                H("Strict modulus bound in the upper half-plane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Weil/sondow2010monotonicity")),
                Blocks(
                    Paragraph(Text(
                        "For every positive ε and every complex z with Im z > 0, the shifted "
                        + "completed-zeta quotient has modulus strictly less than one.")),
                    Paragraph(Text(
                        "Sondow and Dumitrescu's Theorem 1 and Corollary 1 give this comparison "
                        + "after reflection to the right of the critical line. The two "
                        + "arguments have the same imaginary coordinate and distances "
                        + "|Im z − ε| and Im z + ε from the line. If the smaller distance "
                        + "is zero, continuity and a comparison at an intermediate distance "
                        + "give the strict inequality. Lean proves the bound by comparing "
                        + "the paired Hadamard factors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-xi-boundary-energy"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_boundary_energy"),
                H("Energy on the real boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Fourier/axler2001harmonicfunctiontheory")),
                Blocks(
                    Paragraph(Text(
                        "Let ε and a be positive real numbers. Write Ξ(z) = ξ(1/2 + iz) "
                        + "and Bε(z) = Ξ(z − iε)/Ξ(z + iε). The functional equation identifies "
                        + "Bε with the shifted xi scattering quotient. Against the centered "
                        + "Cauchy probability measure of scale a, the integral of "
                        + "|1 − Bε(t)|² over real t is 2(1 − Re Bε(ia)).")),
                    Paragraph(Text("The frozen theorem "),
                        Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                        Text(" places all zeros of Ξ on the real axis. The denominator is "
                        + "therefore nonzero for Im z > −ε, where the quotient is holomorphic. "
                        + "Each paired "
                        + "factor has modulus at most one in the closed upper half-plane. "
                        + "For Im z > 0, fix one positive zero ordinate and one copy in its "
                        + "multiplicity fiber. Every finite product containing that copy is "
                        + "bounded by its strictly smaller modulus, which bounds the limit "
                        + "as well. Reflection gives unit modulus for real z and makes the "
                        + "Poisson defect integral vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-xi-interior-energy"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_interior_energy"),
                H("Energy on the line at shift height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Fourier/axler2001harmonicfunctiontheory")),
                Blocks(
                    Paragraph(Text(
                        "For the same positive ε and a, integrate |1 − Bε(t + iε)|² "
                        + "against the centered Cauchy law of scale a. This equals "
                        + "2(1 − Re Bε(i(a + ε))) minus the integral, under the same law, "
                        + "of one minus the product over all signed ordinates γ of "
                        + "(t − γ)²/((t − γ)² + 4ε²), with each ordinate repeated by "
                        + "its analytic multiplicity.")),
                    Paragraph(Text(
                        "The product of squared moduli of the paired complex factors "
                        + "converges to the squared modulus of Bε(t + iε). Reflection "
                        + "reindexes the negative ordinates and preserves the multiplicity "
                        + "fibers. Each signed factor belongs to [0, 1], so its finite "
                        + "products decrease under inclusion and have a limit. Regrouping "
                        + "the positive and reflected negative factors identifies that "
                        + "limit with the paired product, including when a factor is zero.")),
                    Paragraph(Text(
                        "The identities hold for fixed positive ε. Passing to ε tending to "
                        + "zero and removing the completion factor in the Möbius error "
                        + "require additional estimates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Scattering/FiniteScatteringCascade")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Zeros/GRH")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Zeros/Resolvent/XiSquareExteriorRemainder")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData"))
        ]));
}
