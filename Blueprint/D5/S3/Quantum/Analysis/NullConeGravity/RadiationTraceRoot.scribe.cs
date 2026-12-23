using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class RadiationTraceRootDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive radiation density has an exact quadratic response to trace momentum and its gradient.",
        H("Quadratic trace coefficient of the radiation density"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radiation-trace-root"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/RadiationTraceRoot.radiation_trace_root"),
                H("Second coefficient of the positive radiation branch"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The normalized energy on the trace momentum germ is the square of one minus the linear amplitude. The squared spatial momentum starts at second order. The positive rest-energy variable solves the resulting quadratic equation, and the normalized density is a positive fourth root.")),
                    Paragraph(Text("Rationalizing the inner square root gives an exact second-order correction to the rest energy. Subtract the fourth power of the affine density response and factor the difference of fourth powers. The remaining denominator tends to four. The two contributions in the numerator give the coefficient three eighths of the squared trace amplitude minus one eighth of the gradient parameter.")),
                    Paragraph(Text("Both radicands equal one at the expansion point. Their continuity makes the factorization valid on a two-sided punctured neighborhood for every real choice of the two parameters."))),
                DescribeRole.Theorem)
        ), []));
}
