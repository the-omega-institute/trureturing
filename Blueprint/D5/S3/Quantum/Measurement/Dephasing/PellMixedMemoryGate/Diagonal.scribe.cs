using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate;

internal sealed class DiagonalMixedMemoryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Diagonal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact diagonal memory return and its minimum linear entropy.",
        H("Returning the diagonal memory of a rational half-turn"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("diagonal-memory-return"),
                DeclarationHandle.Create(Module + "diagonal_memory_return_iff"),
                H("Each positive probability has even multiplicity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let A = I + J for a rational skew matrix J with square -I on a nonempty finite data space. "
                    + "A rational orthogonal joint gate returns the nonnegative diagonal memory in product with A rho A transpose divided by two for every rational data density exactly when each positive memory weight occurs an even number of times. "
                    + "The maximally mixed input fixes the memory eigenspaces. A coordinate ray fixes one data direction in each eigenspace. The resulting rational Gram matrix gives the parity constraint, and pairing memory coordinates constructs the gate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-memory-entropy-floor"),
                DeclarationHandle.Create(Module + "diagonal_linear_entropy_lower"),
                H("Reusable diagonal memory has linear entropy at least one half"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The diagonal probabilities sum to one. Every positive probability occurs at least twice, so each is at most one half. Summing their squares bounds the purity by one half."))),
                DescribeRole.Theorem),
            Paragraph(Text("Two equal slots attain the floor. Each slot has weight one half, so the weights sum to one, "
                + "the linear entropy is one half, and the even multiplicity criterion supplies the exact return.")),
            Paragraph(Text("[Book proof in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-diagonal-observer-floor) · "
                + "[Book proof in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-diagonal-observer-floor) · "
                + "[Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407822096)")))));
}
