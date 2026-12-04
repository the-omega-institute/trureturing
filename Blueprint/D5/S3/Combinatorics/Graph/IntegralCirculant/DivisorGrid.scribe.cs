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
            Describe.Lean(DescribeId.Create("ordinaryspectrum"), DeclarationHandle.Create(Prefix + "ordinarySpectrum"),
                H("Ordinary adjacency spectrum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For every natural order n and finite divisor set D, ordinarySpectrum(n,D) is the multiset of real roots of the characteristic polynomial of adjacency(n,D), with algebraic multiplicity."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ordinaryspectrum-divisors"), DeclarationHandle.Create(Prefix + "ordinarySpectrum_divisors"),
                H("Totient multiplicities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For positive order n and D a subset of all divisors of n, the ordinary spectrum is the sum over divisors g of n of φ(n/g) copies of the real part of the sum over d in D of the Ramanujan sum c(n/d,g). Coincident values add their multiplicities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordinaryspectrum-eq-intspectrum"), DeclarationHandle.Create(Prefix + "ordinarySpectrum_eq_intSpectrum"),
                H("Integer spectrum agrees with adjacency roots"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For positive n and every D contained in the divisors of n, the ordinary spectrum equals the multiset map of the integer Ramanujan spectrum under the integer-to-real cast."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectruminjective"), DeclarationHandle.Create(Prefix + "spectrumInjective"),
                H("Spectral injectivity at a fixed order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For each natural order n, the proposition says that for any finite sets D,E contained in the proper divisors of n, equality of their ordinary adjacency-root multisets implies D equals E."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("localentry-top-eq-totient"), DeclarationHandle.Create(Prefix + "localEntry_top_eq_totient"),
                H("Local maximal-row weights"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For prime p and natural a ≤ i, the local prime-grid entry at row i and column a equals the integer cast of the totient of p^a."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectrum-injective-of-mask-injective"), DeclarationHandle.Create(Prefix + "spectrum_injective_of_mask_injective"),
                H("From mask injectivity to adjacency spectral injectivity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For pairwise distinct natural primes p,q,r, assume the expanded integer spectrum is injective on masks a,b below 2048. For D,E subsets of the proper positive divisors of p²qr, equality of the ordinary adjacency-root multisets at D and E implies D equals E. An actual divisor is recovered from its column, and the zero column is excluded by properness."))), DescribeRole.Theorem)), []));

}
