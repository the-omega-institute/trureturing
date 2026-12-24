using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class HilbertBasisRayleighGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/HilbertOperators/HilbertBasisRayleighGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weighted Parseval bound for the residual from a selected Hilbert-basis mode.",
        H("Hilbert-basis Rayleigh gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-moment"),
                DeclarationHandle.Create(Prefix + "weightedMoment"),
                H("Weighted squared coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a Hilbert basis indexed by the natural numbers, an extended nonnegative weight sequence w and a vector f, sum w(i) times the squared magnitude of the inner product of the i-th basis vector with f. The moment is an extended nonnegative real."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rayleigh-gap"),
                DeclarationHandle.Create(Prefix + "rayleigh_gap"),
                H("Rayleigh bound and threshold equality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let e be a real or complex Hilbert basis indexed by the natural numbers, and fix an index k. Let w be an extended nonnegative weight sequence with w(k) = a and w(i) ≥ b for i > k, where a and b are finite and 0 ≤ a ≤ b. If f is orthogonal to e(i) for i < k, its weighted moment is at least a times its squared norm plus (b − a) times the squared norm of the residual f − ⟨e(k), f⟩e(k). If a < b, the moment is at most a times the squared norm exactly when f equals ⟨e(k), f⟩e(k).")),
                    Paragraph(Text("At index k the residual coordinate vanishes. Every other residual coordinate equals the corresponding coordinate of f, and all coordinates before k vanish by hypothesis. The pointwise weighted comparison sums to the stated bound by Parseval. The threshold is finite, so the positive gap coefficient forces the residual to vanish at threshold. On the selected line the moment has just the k-th contribution.")),
                    Paragraph(Text("For nonnegative nondecreasing real weights λ, take a = λ(k) and b = λ(k+1). The estimate identifies a limiting Airy eigenline once the earlier modes have been removed and the limiting energy reaches the corresponding threshold. https://github.com/the-omega-institute/trureturing/issues/42163"))),
                DescribeRole.Theorem))));
}
