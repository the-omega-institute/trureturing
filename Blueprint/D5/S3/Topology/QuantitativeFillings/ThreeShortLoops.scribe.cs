using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class ThreeShortLoopsDocument : IScribeDocumentDefinition
{
    private static AssessedProvenance Source => AssessedProvenance.FromLiterature(
        LibraryNoteRef.Create("D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three short member loops simulate a lifted triangle", H("Three short member loops simulate a lifted triangle"),
        Blocks(Describe.Lean(DescribeId.Create("threeshortloops-three-short-loops"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/ThreeShortLoops.three_short_loops"),
                H("Three member contractions cost at most three R"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("Six member-center paths and three intersection paths meet at one common source vertex. The first relative replacement lies in the middle member, and the second lies in the last member. After a free intersection-path cancellation, the remaining loop lies in the first member. Each comparison loop has length at most 2 D1 + 2 D2, and the resulting source replacement has cost at most 3 R. No bound is imposed on intermediate lengths. The ambient short-loop premise is supplied by native subcomplex contractions through the inclusion theorem."))), DescribeRole.Theorem))));
}
