using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class MemberFillingsDocument : IScribeDocumentDefinition
{
    private static AssessedProvenance Source => AssessedProvenance.FromLiterature(
        LibraryNoteRef.Create("D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual subcomplex paths and local fillings", H("Actual subcomplex paths and local fillings"),
        Blocks(Describe.Lean(DescribeId.Create("memberfillings-short-fillings-of-local"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/MemberFillings.shortFillings_of_local"),
                H("Native member certificates give ambient certificates"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("A supported ambient path has its initial singleton and every actual edge in the member. Restriction turns it into a native path of that subcomplex with the same length. The inclusion maps every elementary move and preserves genuine triangles and their exact counts. Consequently a native member contraction of each short loop supplies the ambient short-loop premise. Every intermediate path in the native certificate belongs to the member; vertex membership alone is insufficient for a non-induced subcomplex."))), DescribeRole.Theorem))));
}
