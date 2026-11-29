using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class ShorCountingCyclicReturnsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic returns in the Shor counting marginal",
        H("Cyclic returns in the Shor counting marginal"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("counting-marginal-fourier-coefficient"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorCountingCyclicReturns.counting_marginal_fourier_coefficient"),
                H("Fourier coefficients count cyclic returns"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each lag, the Fourier moment counts the fraction of input indices whose work coordinates agree after a cyclic shift. Split the count into shifts that stay within the control interval and shifts that wrap through zero. The two groups have sizes Q minus the lag and the lag. The orbit labels agree in the first group when the period divides the lag and in the second group when it divides Q minus the lag."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("counting-zero-bias"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_bias"),
                H("The zero-outcome probability and its bias"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At outcome zero, add the amplitudes belonging to the same orbit label before taking a squared norm. The resulting collision count is the sum of the squared sizes of the residue classes. Dividing Q by the order gives the common part of their sizes and a remainder that counts the larger classes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("counting-zero-divisibility"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorCountingCyclicReturns.counting_zero_eq_inverse_order_iff_dvd"),
                H("The uniform-residue value detects divisibility"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bias vanishes exactly when the remainder is zero. In that case, the order divides the control dimension and the outcome-zero probability is one over the order."))),
                DescribeRole.Theorem))));
}
