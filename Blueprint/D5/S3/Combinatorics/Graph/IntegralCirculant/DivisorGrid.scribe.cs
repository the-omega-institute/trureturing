using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class DivisorGridDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid.";
    private static readonly LibraryNoteRef So = LibraryNoteRef.Create("D5/L/Fourier/so2006integralcirculant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each proper-divisor subset at a three-prime order gives an eleven-bit mask whose expanded integer rows reproduce the adjacency-root multiset.",
        H("Prime-power grid for divisor masks"), Blocks(
            Describe.Lean(DescribeId.Create("localentry-top-eq-totient"), DeclarationHandle.Create(Prefix + "localEntry_top_eq_totient"),
                H("Local maximal-row weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For prime p and natural a ≤ i, the local prime-grid entry at row i and column a equals the integer cast of the totient of p^a."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectrum-injective-of-mask-injective"), DeclarationHandle.Create(Prefix + "spectrum_injective_of_mask_injective"),
                H("From mask injectivity to adjacency spectral injectivity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For pairwise distinct natural primes p,q,r, assume the expanded integer spectrum is injective on masks a,b below 2048. For D,E subsets of the proper positive divisors of p²qr, equality of the ordinary adjacency-root multisets at D and E implies D equals E. An actual divisor is recovered from its column, and the zero column is excluded by properness."))), DescribeRole.Theorem)), []));

}
