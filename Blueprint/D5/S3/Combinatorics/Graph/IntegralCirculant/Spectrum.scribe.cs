using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class SpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum.";
    private static readonly LibraryNoteRef So = LibraryNoteRef.Create("D5/L/Fourier/so2006integralcirculant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary real adjacency roots have an exact expansion by gcd class and by integer Ramanujan value.",
        H("Ordinary integral circulant spectra"), Blocks(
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
                Blocks(Paragraph(Text("For each natural order n, the proposition says that for any finite sets D,E contained in the proper divisors of n, equality of their ordinary adjacency-root multisets implies D equals E."))), DescribeRole.Definition)), []));

}
