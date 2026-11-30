using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prices of wires: the definition", H("Prices of wires: the definition"),
        Blocks(
            Paragraph(Text("For a field K and a finite set V of parties, `Prices K V` is the closure (for pointwise limits) of the multiples c·d_F, c ≥ 0, of the metrics d_F(u,v) = F.e u v of the spectral points F over V. A function w on pairs of any set Y is a price (`IsPrice K w`) if its pull-backs to finite sets are in `Prices`. That prices are pseudometrics, closed under pull-backs, multiples and limits, and compact below a bound is in `Paper/Prices.lean`. At the end there are two lemmas on the entries of a wire, for the files that compute with them.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Basic.isPrice_zero"),
                H("isPrice_zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("0 is a price.")))))));
}
