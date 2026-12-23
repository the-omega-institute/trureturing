using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class TraceSliceWeylStabilizerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Universal Weyl restriction selects even generators in the trace coordinates.",
        H("Polynomial Weyl transformations preserving the trace slice"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("trace-slice-weyl-stabilizer"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/TraceSliceWeylStabilizer.trace_slice_weyl_stabilizer"),
                H("Classification of universal trace-slice generators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use real polynomial symbols in canonical position and momentum variables, and take a nonzero Weyl parameter. The coordinate slice fixes the selected variables to zero.")),
                    Paragraph(Text("The evaluated Weyl bracket sums products of centered Taylor coefficients at odd total orders. The dual coefficient interchanges positions and momenta. A centered monomial probe isolates one odd coefficient at a time.")),
                    Paragraph(Text("The bracket with every polynomial observable vanishes at every point on the slice exactly when the generator depends only on the selected coordinates and is even under their simultaneous reversal."))),
                DescribeRole.Theorem)
        ), []));
}
