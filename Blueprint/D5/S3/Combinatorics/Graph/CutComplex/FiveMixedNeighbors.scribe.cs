using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CutComplex;

internal sealed class FiveMixedNeighborsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors";
    private const string SameMinimum = "D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Exchange of disconnected five-sets with different minimum neighbors.",
            "evidence-not-specified-by-formal-manifest"),
        H("Exchange with different minimum neighbors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("five-cycle-at"),
                DeclarationHandle.Create(Module + ".HasFiveCycleAt"),
                H("A five-cycle through a vertex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cycle through w consists of w and four further distinct "
                    + "vertices with consecutive edges and an edge back to w."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("exchange-mixed-neighbors"),
                DeclarationHandle.Create(Module + ".exchange_mixed_neighbors"),
                H("Exchange for different neighbor sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let S and T be disconnected five-sets containing u, with different "
                        + "neighbor sets at u, and S before T in the comparison at u. The ambient graph "
                        + "is simple and linearly ordered. The neighbors of u form a finite type, u has "
                        + "degree at most three, there is no four-cycle, and no five-cycle passes through "
                        + "u. Then the two sets satisfy "), Ref(SameMinimum + ".SameMinimumExchange"),
                        Text(".")),
                    Paragraph(Text("If the tails agree, use the earlier set as the exchange witness. "
                        + "Otherwise use a vertex from the earlier tail outside the later tail and "
                        + "split by the number of neighbors of u in the later set."))),
                DescribeRole.Theorem))));
}
