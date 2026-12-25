using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class TwinIncidenceCompressionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact twin-column compression of the physical route cone",
        H("Exact twin-column compression of the physical route cone"), Blocks(
            Describe.Lean(DescribeId.Create("twin-row-compression"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/TwinIncidenceCompression.twin_row_compression"),
                H("The full individual row probability cone equals the compressed class cone"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identical branching columns are indexed by finite packets of potentially different cardinalities. Class-mass aggregation and two finite Cauchy inequalities bound the full fidelity after subtracting the diagonal correction; a uniform lift gives exact equality. This is the actual arbitrary two-probability row criterion of IncidenceRecoveryCone, not an approximate relaxation. The own-route excess must be nonnegative and no larger than the class cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("twin-redirect-preserves"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/TwinIncidenceCompression.twin_redirect_preserves"),
                H("Within-class cross mass can be redirected to the own route without losing feasibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The ratio of cross-reference and own-Schmidt denominators is at least one. A uniform lift gives a necessary compressed condition even if the old own-route coefficient is smaller than its same-class cross coefficient. Given the physical diagonal coefficient budget, the redirected full row cone is feasible whenever the original symmetric twin row cone was feasible. This proves the finite scalar compression and redirection; the monomial group realization, CPTP averaging and optimal channel reduction are separate paper-level arguments."))), DescribeRole.Theorem))));
}
