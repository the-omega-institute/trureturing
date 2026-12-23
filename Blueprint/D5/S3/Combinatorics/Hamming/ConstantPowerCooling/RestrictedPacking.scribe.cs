using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class RestrictedPackingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/RestrictedPacking.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Packing edges with restricted endpoints.",
        H("Exact capacity"),
        Blocks(
            Describe.Lean(DescribeId.Create("restricted-packing"),
                DeclarationHandle.Create(Prefix + "exact_capacity"),
                H("Extending an interior optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Record only the restricted endpoints of each edge. Take every edge with empty support and one representative for each distinct singleton support. The remaining usable supports avoid these singleton vertices, so any optimal packing on the interior extends by all the chosen edges. Conversely each packing uses at most one edge per touched singleton vertex, and its nonempty supports avoiding those vertices form an interior packing. With all endpoints restricted in a simple graph the interior problem is ordinary matching."))),
                DescribeRole.Theorem)),
        []));
}
