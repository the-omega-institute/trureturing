using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.OrderPolytope;

internal sealed class DeletionWindowMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindowMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The third-to-first deletion moment ratio bounds the marked window second moment.",
        H("Deletion-window moment comparison"),
        Blocks(Describe.Lean(
            DescribeId.Create("windowmoment-three-div-one-le"),
            DeclarationHandle.Create(Module + ".windowMoment_three_div_one_le"),
            H("Deletion-window moment comparison"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                    Paragraph(Text("Tail integration converts deletion-window powers to moments of the normalized survival "
                        + "density. Matching its first moment to the Beta law bounds the third deletion moment "
                        + "divided by the first. The internal moment comparison also identifies equality with "
                        + "almost-everywhere agreement of the two densities."))),
            DescribeRole.Theorem))));
}
