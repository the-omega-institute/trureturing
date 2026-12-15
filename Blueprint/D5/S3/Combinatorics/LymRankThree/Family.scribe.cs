using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.LymRankThree;

internal sealed class LymRankThreeFamilyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/LymRankThree/Family";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/hornpaprzyckiwalsh2026lym");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Maximal antichains of rank at most three, LYM weight, and the graph on active vertices.",
            "unbounded-symbolic-proof"),
        H("Maximal antichains and active vertices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rank-three-maximal"),
                DeclarationHandle.Create(Module + ".RankThreeMaximal"),
                H("Rank-three maximal antichains"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For a family of subsets of a finite ground set, inclusion between two members forces"
                        + " equality. Every subset of the ground set is comparable by inclusion with a family member,"
                        + " and every member has cardinality at most three.")),
                    Paragraph(Text(
                        "Maximality quantifies over the whole Boolean lattice. If the empty set belongs to the"
                        + " family, the family consists of that member alone."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lym-weight"),
                DeclarationHandle.Create(Module + ".lymWeight"),
                H("LYM weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "On a ground set of size N, each member of size k contributes 1 divided by the binomial"
                        + " coefficient N choose k. A family consisting of the empty set has weight one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("absent-pair-graph"),
                DeclarationHandle.Create(Module + ".absentPairGraph"),
                H("The graph of absent pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "A vertex is active when its singleton is absent from the family. Distinct active vertices"
                        + " are adjacent when their pair is absent. All members of size two or three use active"
                        + " vertices. When the empty set is absent, a triple of active vertices belongs to the family"
                        + " exactly when its three pairs are edges."))),
                DescribeRole.Definition))));
}
