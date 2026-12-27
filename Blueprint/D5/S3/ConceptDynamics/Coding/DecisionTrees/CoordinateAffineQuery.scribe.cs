using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class CoordinateAffineQueryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact two-query identification for a class containing all coordinatewise affine maps.",
        H("Two-query identification of coordinate-affine extensions"),
        Blocks(
            Describe.Lean(DescribeId.Create("coordinate-affine-maps"),
                DeclarationHandle.Create(Owner + "coordinateAffineMaps"), H("The coordinatewise affine class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a field, each output coordinate applies a scalar affine map to the corresponding input coordinate. Constant maps are allowed at every coordinate. The class consists of the resulting functions on the full coordinate product."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coordinate-affine-transcript"),
                DeclarationHandle.Create(Owner + "observe"), H("Whole-point transcript"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each query selects a point and receives its full image. A deterministic passive protocol can use this image to choose what to ask next or to stop. The transcript records each query and its actual answer."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coordinate-affine-two-queries"),
                DeclarationHandle.Create(Owner + "two_queries_iff"), H("When two evaluations suffice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any field and coordinate type, take a class containing every coordinatewise affine map. It admits an injective transcript of length at most two on every actual run exactly when it is the coordinatewise affine class. That class is identified by the zero vector and the all-ones vector, which determine each scalar affine map.")),
                    Paragraph(Text("In a strict extension, follow the first response of a map outside the base class. If the protocol stops there, a constant map gives the same response. Otherwise, the second query is fixed on this branch. When it changes every coordinate, interpolate the two observed values independently at each coordinate to match the extra map. If some coordinate repeats, a constant map and a map which varies only at that coordinate collide on both queries in the same branch. The actual-run budget makes the coincident transcripts complete."))),
                DescribeRole.Theorem)),
        []));
}
