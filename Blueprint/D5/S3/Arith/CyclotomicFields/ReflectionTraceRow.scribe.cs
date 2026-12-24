using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionTraceRowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Newton identities for a norm-one translation modulo p squared.",
        H("Newton identities for a norm-one translation modulo p squared"),
        Blocks(
            Describe.Lean(DescribeId.Create("translated-norm-eq-neg-trace"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceRow.translated_norm_eq_neg_trace"),
                H("Under the power-sum bounds the top coefficient is the negative first trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For prime p≥3, let e(k), s(k) be values in ZMod(p²). Assume s(1)²=0, s(j)=0 for all j≥2, e(1)=s(1), the Newton recurrence k e(k)=Σ_(0≤i<k)(−1)^i e(k−1−i)s(i+1) for 0<k<p, and the norm-one coefficient equation summing e(k) over 1≤k≤p. Each intermediate e(k) vanishes by induction and invertibility of k modulo p². Then e(p)=−s(1). Applying the identity to u−1 requires its elementary symmetric and power sum assignments, a norm-one unit u, and the trace bounds from the different of exponent 2(p−1) in a cyclic degree-p break-one extension. The ramification and trace-ideal identification is an additional number-theoretic proof obligation."))), DescribeRole.Theorem))));
}
