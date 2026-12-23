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
                    Paragraph(Text("At logarithmic threshold s, use log(zₚ) + s for a predecessor coordinate zₚ and "
                        + "−log(1 − z_q) − s for a successor coordinate z_q. Coordinates incomparable with the "
                        + "mark are unchanged. The window constraints form convex sections and the Jacobian of "
                        + "the inverse transformation is the exponential of an affine function. "
                        + "The finite-dimensional Prékopa–Leindler inequality "
                        + "gives the multiplicative concavity bound for section mass."))),
            DescribeRole.Theorem))));
}
