using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers;

internal sealed class CefsChargeCancellationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ChargeCancellation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/cherneichhornfusellers2026pdobijection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Alternating paths recover the original count fibres.",
            "evidence-not-specified-by-formal-manifest"),
        H("Recovering the count by alternating paths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cefs-chargecancellation-unmatchedequiv"),
                DeclarationHandle.Create(Module + ".unmatchedEquiv"), H("Unmatched endpoints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let F be a bijection of the two finite sides and H a second matching on chosen subsets. Start "
                        + "at a vertex outside the domain of H, cross by F and cross back by the inverse of H whenever it "
                        + "applies. An unmatched start has no incoming alternating step. A repeated vertex before "
                        + "termination can be traced backwards to contradict this property. The number of vertices on the "
                        + "left therefore bounds the walk. The inverse starts on the right and reverses the edges."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-chargecancellation-countequiv"),
                DeclarationHandle.Create(Module + ".countEquiv"), H("Descending recovery of the count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Label the j occupied positions of each count-j object by an ordered word in four symbols, with "
                        + "charges +1, -1, 0 and 0. Given a charge-preserving equivalence on all labeled objects in a "
                        + "finite count range, the charge-k restriction contains counts j at least k. At j = k its only "
                        + "possible word has every position labeled +1.")),
                    Paragraph(Text("For j greater than k, the equivalence already constructed at count j gives the second matching "
                        + "by preserving the label word. The endpoint equivalence pairs the count-k objects. The recursive "
                        + "construction decreases the difference between the maximum count and k."))),
                DescribeRole.Definition))));
}
