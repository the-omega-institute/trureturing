using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class DeletionWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Logarithmic coordinates give a log-concave deletion-window mass.",
        H("Log-concavity of the transformed window mass"),
        Blocks(Describe.Lean(
            DescribeId.Create("transformedmass-rpow-mul-le"),
            DeclarationHandle.Create(Module + ".transformedMass_rpow_mul_le"),
            H("Log-concavity of the transformed window mass"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("Use negative logarithms of one minus predecessor coordinates and of successor "
                        + "coordinates. In these coordinates the window constraints form convex sections and the "
                        + "Jacobian is exponential affine. The finite-dimensional Prékopa–Leindler inequality "
                        + "gives the multiplicative concavity bound for section mass."))),
            DescribeRole.Theorem))));
}
