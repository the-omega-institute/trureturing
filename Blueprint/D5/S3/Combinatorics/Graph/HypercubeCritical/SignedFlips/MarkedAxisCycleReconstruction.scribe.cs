using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.SignedFlips;

internal sealed class MarkedAxisCycleReconstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Contraction along a marked axis determines the closed chain from its part off that axis.",
        H("Closed chains from their off-axis part"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("marked-axis-unique-closed-lift"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/MarkedAxisCycleReconstruction.existsUnique_closed_lift"),
                H("Unique closed lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let d and ε be contractions whose defining linear forms both take value one "
                        + "on e. The off-axis projection sends x to x − e · ε(x). For each b killed by ε, "
                        + "there is exactly one x killed by d with off-axis projection b.")),
                    Paragraph(Text("The lift is b − e · d(b). The contraction identities prove it is closed "
                        + "and has the required projection. Applying d to the projection equation "
                        + "forces ε(x) = −d(b), which determines x.")),
                    Paragraph(Text("In the cube exterior algebra, d is contraction by the sum coordinate "
                        + "functional and ε singles out one axis. The lift recovers all through-axis "
                        + "coefficients from the oriented boundary of the off-axis part."))),
                DescribeRole.Theorem)),
        []));
}
