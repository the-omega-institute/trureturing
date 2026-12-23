using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class DeletionWindowEqualityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowEquality";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Corrected deletion mass controls equality in the sharp window moment bound.",
        H("Strictness in the deletion-window moment bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("window-moment-strict-from-corrected-mass"),
            DeclarationHandle.Create(Module + ".windowMoment_three_div_one_lt_of_correctedMass_lt"),
            H("Growth of the corrected mass gives a strict moment bound"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Remove the exponential factor due to the comparable coordinates. "
                + "Equality in the matched-mean Beta comparison forces the corrected mass to be constant "
                + "at positive thresholds. A strict increase between two positive thresholds therefore "
                + "forces strictness in the ratio of the third deletion-window moment to the first."))),
            DescribeRole.Theorem))));
}
