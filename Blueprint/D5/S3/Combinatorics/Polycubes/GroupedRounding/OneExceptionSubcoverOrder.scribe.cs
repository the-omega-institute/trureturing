using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OneExceptionSubcoverOrderDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Polycubes + "GroupedRounding/OneExceptionSubcoverOrder";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/kurz2012minimum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The one-exception change bound survives increasing row restriction and regrouping.",
        H("One-exception row orders on a subcover"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-order-one-exception"),
            DeclarationHandle.Create(Module + ".retained_order_one_exception"),
            H("Transport of the one-exception change bound"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Take two finite families of sets of axes, with the second contained in the first. "
                    + "Their nonempty row listings agree along an increasing selection of positions from "
                    + "the first listing. Each occupied membership pattern is the set of family rows "
                    + "containing some axis. Designate one pattern in the first family and assume all "
                    + "other patterns change their membership bit at most twice along the first listing.")),
                Paragraph(Text(
                    "Intersect each old pattern with the second family. Restricting the mask of an "
                    + "axis gives exactly that axis's new mask, so the map reaches every new pattern. "
                    + "Several old patterns can have the same image. Any new pattern different from "
                    + "the image of the designated pattern has an ordinary preimage. Its column is "
                    + "an increasing subsequence of that preimage's column, so the two-change bound "
                    + "follows from the single-column restriction theorem.")),
                Paragraph(Text(
                    "The designated image keeps exactly the selected bits of the old designated "
                    + "pattern. If those bits are constant, its change count is zero and every "
                    + "new pattern satisfies the bound. If a selected row differs from the first "
                    + "selected row, some axis distinguishes them. Its new mask supplies a varying "
                    + "choice in the constant case. When the designated image varies, it already "
                    + "supplies the choice.")),
                Paragraph(Text(
                    "The listings may repeat or omit family rows, and the selection may retain "
                    + "just one row. The inclusion premise concerns the whole second family, "
                    + "including any unlisted rows, because regrouping uses the whole family."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "MembershipParityFill"))
        ]));
}
