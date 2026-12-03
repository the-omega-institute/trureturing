using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class PrescribedRankAntichainDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/bonato2025liminalburning");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite ground set of size at least four times the desired multiplicity plus four supports the same multiplicity at each rank from three to two below the top.",
        H("Antichains with prescribed multiplicities by rank"),
        Blocks(
            Describe.Lean(DescribeId.Create("exists-fixed-k-rank-antichain"),
                DeclarationHandle.Create(Module + ".exists_fixed_k_rank_antichain"),
                H("Prescribed-rank antichains"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "Let U be a finite ground set and k ≥ 1. If U has at least 4k + 4 elements, there is a "
                        + "family with exactly k subsets of U of rank r at every rank from 3 to |U| − 2, and empty "
                        + "fibers outside this interval. Any two distinct members across the family are "
                        + "incomparable under inclusion.")),
                    Paragraph(Text(
                        "The construction builds a rainbow Sperner seed, uses disjoint reserves to produce k "
                        + "choices at each rank, then joins two rank bands with a marker and relative complements."))),
                DescribeRole.Theorem))));
}
