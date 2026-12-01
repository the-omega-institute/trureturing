using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Complementary;

internal sealed class PetzComplementaryCurvatureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Complementary/PetzComplementaryCurvature.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp scalar and finite matrix comparisons of BKM, SLD and RLD curvature.",
        H("Sharp complementary curvature comparison"),
        Blocks(
            Entry("scalar-curvature", "bkm_le_rld_third_add_sld",
                "Scalar bound for positive eigenvalues",
                "For positive a and b, the reciprocal of the BKM logarithmic mean is bounded by "
                + "one third of (a+b)/(2ab) plus two thirds of 2/(a+b). The diagonal case is included. "
                + "For distinct eigenvalues, the power series in (a-b)/(a+b) bounds the higher even "
                + "powers by a geometric tail with coefficients at most one third."),
            Entry("scalar-sharpness", "exists_scalar_counterexample_of_lt_third",
                "The scalar coefficient is sharp",
                "For every c below one third, there are positive a and b with a+b=2 for which the "
                + "BKM weight exceeds c times the RLD weight plus (1-c) times the SLD weight. "
                + "The quadratic term of the series gives the strict violation at a sufficiently small "
                + "positive bias."),
            Entry("spectral-curvature", "spectral_bkm_le_rld_third_add_sld",
                "Finite matrix comparison",
                "For a positive definite reference and a complex matrix direction, sum the "
                + "scalar comparison against the squared moduli of the direction in the reference "
                + "eigenbasis. The SLD term is the existing spectral quantum Fisher information."),
            Entry("spectral-gap", "spectral_sld_gap_le_bkm_gap",
                "Comparison of the gaps against an RLD bound",
                "If the real number C bounds the symmetrized RLD form from above, the BKM gap "
                + "against C is at least two thirds of the SLD gap against C. The preparation "
                + "Schur complement, entropy differentiation, operational channel sharpness and "
                + "infinite-algebra extensions are separate mathematical obligations."))));

    private static DocumentBlock Entry(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
