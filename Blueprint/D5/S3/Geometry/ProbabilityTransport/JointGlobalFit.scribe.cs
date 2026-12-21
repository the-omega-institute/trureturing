using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointGlobalFitDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointGlobalFit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The support triples determine the global two-moment pairing bound.",
        H("A sharp bound on the full support"),
        Blocks(Describe.Lean(
            DescribeId.Create("all-pairings-le-iff-triples"),
            DeclarationHandle.Create(Gid + ".all_pairings_le_iff_triples"),
            H("Uniform pairing bound and three-point tests"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a finite real measure Q, a continuous readout F, a positive "
                    + "budget rho and a nonnegative tolerance d. Consider signed densities "
                    + "u for which u, w u and u F are integrable, the integrals of u and "
                    + "w u are zero, and the integral of the absolute value of u is at "
                    + "most rho. Every such density pairs with F at most rho times d "
                    + "exactly when the half-interpolation defect is at most d for "
                    + "every ordered triple of distinct support points.")),
                Paragraph(Text(
                    "Two distinct support points bound the pair of affine coefficients "
                    + "in a compact set. The finite fitting theorem gives a nonempty "
                    + "intersection for every finite family of closed constraints. "
                    + "The resulting full-support affine fit cancels under the two "
                    + "moments and bounds the pairing. A violating triple gives a "
                    + "strict witness from its neighborhoods."))),
            DescribeRole.Theorem))));
}
