using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor.Rather;

internal sealed class OuterRadiusDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/rather2026zerodivisor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For primes p < q and a natural number h ≥ 3, the shifted expression is nonzero at every complex y with |y| ≥ 2.",
        H("The outer radius of the shifted polynomial"),
        Blocks(Describe.Lean(
            DescribeId.Create("outerradius"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/OuterRadius.shifted_nonzero_outer"),
            H("The outer radius of the shifted polynomial"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For primes p < q and a natural number h ≥ 3, the shifted expression is nonzero at every complex y with |y| ≥ 2.")),
                Paragraph(Text("The indexed family consisting of the term that avoids all q-divisible layers followed by the positive parts of the low layers in valuation-layer order has even exponents. Strictly decreasing successive differences give exponent multiplicity at most two within this family. The clique terms are bounded separately by their exponent gaps and weights. Direct estimates cover p = 2 with h = 3 or 4."))),
            DescribeRole.Theorem))));
}
