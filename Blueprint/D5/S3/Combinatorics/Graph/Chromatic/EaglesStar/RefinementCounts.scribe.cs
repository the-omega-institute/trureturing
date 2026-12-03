using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class RefinementCountsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/RefinementCounts";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Refinement profiles give Stirling multiplicities for each coarse block.",
        H("Stirling counts for block refinements"),
        Blocks(
            Describe.Lean(DescribeId.Create("coarseningcoefficient-eq-refinementsum"),
                DeclarationHandle.Create(Owner + ".coarseningCoefficient_eq_refinementSum"),
                H("Refinement profiles"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("Within each coarse block, the Stirling number of the second kind counts the refinements with a prescribed number of subblocks. The cutoff bounds the total number of fine blocks."))),
                DescribeRole.Theorem))));
}
