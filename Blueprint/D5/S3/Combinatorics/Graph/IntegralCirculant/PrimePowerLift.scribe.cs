using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class PrimePowerLiftDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.";
    private static readonly LibraryNoteRef So = LibraryNoteRef.Create("D5/L/Fourier/so2006integralcirculant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordinary adjacency spectral injectivity lifts from a loop-inclusive base through a sufficiently large prime or its square.",
        H("Recovery of the prime-power slices"), Blocks(
            Describe.Lean(DescribeId.Create("spectruminjective-large-prime"), DeclarationHandle.Create(Prefix + "spectrumInjective_large_prime"),
                H("Large-prime lift"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("Let m,t,e be natural with m positive, t prime, m coprime to t^e, e equal to 1 or 2, and m < t − 1. Assume equality of integer Ramanujan spectrum multisets at m implies equality of the two divisor sets whenever both are subsets of all positive divisors of m. Then equality of the ordinary adjacency-root multisets at mt^e implies equality of any two proper-divisor subsets. Multiplicity reduction modulo t − 1 selects the layer whose second frequency is trivial. The maximal eigenvalue determines the degree digits. Each layer digit lies in an integer interval of width m, which makes mixed-radix decoding unique. Its coordinate projections give the base spectra."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("base15"), DeclarationHandle.Create(Prefix + "base15"),
                H("Base spectrum at 15"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For arbitrary finite subsets D and E of all positive divisors of 15, equality of their integer Ramanujan spectrum multisets implies D equals E. The all-divisor domain permits the uniform loop and is the base condition used in slice recovery."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("base45"), DeclarationHandle.Create(Prefix + "base45"),
                H("Base spectrum at 45"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For arbitrary finite subsets D and E of all positive divisors of 45, equality of their integer Ramanujan spectrum multisets implies D equals E. The all-divisor domain permits the uniform loop and is the base condition used in slice recovery."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("base75"), DeclarationHandle.Create(Prefix + "base75"),
                H("Base spectrum at 75"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For arbitrary finite subsets D and E of all positive divisors of 75, equality of their integer Ramanujan spectrum multisets implies D equals E. The all-divisor domain permits the uniform loop and is the base condition used in slice recovery."))), DescribeRole.Theorem)), []));

}
