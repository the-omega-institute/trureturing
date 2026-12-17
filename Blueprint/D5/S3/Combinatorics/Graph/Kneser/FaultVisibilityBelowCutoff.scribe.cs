using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class FaultVisibilityBelowCutoffDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mutual and outer fault-visibility maxima in the original two-element Kneser graph both equal (n choose 2) − k − 7 when 60 ≤ k and k + 9 ≤ n ≤ 2k + 5.",
        H("Kneser visibility maxima below the order cutoff"),
        Blocks(
            Paragraph(Text("This range addresses two parts of Problem 1 in Cicerone's arXiv:2612.20000v1. Write B = (n − 3 choose 2) and r = B − (k + 1). Throughout the range k + 1 < B and n < 2r + 3.")),
            Describe.Lean(DescribeId.Create("kneser-below-cutoff-mutual-exact"),
                DeclarationHandle.Create(Prefix + "mutual_below_cutoff_exact"),
                H("Exact mutual maximum on the original Kneser graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every pair of natural numbers k,n with 60 ≤ k and k + 9 ≤ n ≤ 2k + 5, the greatest attainable cardinality of a mutual set is (n choose 2) − k − 7. In Definition 2.1, every distinct nonadjacent pair with both endpoints selected needs k + 1 internally disjoint shortest paths in the original graph, with all internal vertices outside the selection.")),
                    Paragraph(Text("By Lemmas 4.1 and 6.5, a triple containing at least two selected pairs must have at least k + 1 omitted pairs disjoint from it. If a mutual set is larger than the bound, take a subfamily omitting exactly k + 6 pairs. Degree counting in its omitted graph produces a triple that contains at most one omitted pair and meets at least six omitted pairs. The triple therefore activates the constraint in the original selection and leaves at most k disjoint omissions.")),
                    Paragraph(Text("Omit the k + 7 consecutive pairs of a path on k + 8 ground vertices. Its maximum degree is two, so every triple meets at most six omitted pairs. The remaining omitted pairs provide the required middle vertices, and the selection attains the bound."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-below-cutoff-mutual"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("kneser-below-cutoff-outer-exact"),
                DeclarationHandle.Create(Prefix + "outer_below_cutoff_exact"),
                H("Exact outer maximum on the original Kneser graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every pair of natural numbers k,n with 60 ≤ k and k + 9 ≤ n ≤ 2k + 5, the greatest attainable cardinality of an outer set is (n choose 2) − k − 7. In Definition 2.2(ii), every distinct nonadjacent pair with at least one selected endpoint needs k + 1 internally disjoint shortest paths in the original graph, with all internal vertices outside the selection.")),
                    Paragraph(Text("Definition 2.2(ii) and Lemma 4.1 give the same disjoint-omission constraint for each triple containing at least one selected pair. The mutual upper bound applies because every triple containing two selected pairs is also active for the outer condition. The same path of omitted pairs leaves at least k + 1 disjoint omissions for every triple and hence attains the outer bound."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cicerone-2026-kneser-below-cutoff-outer"),
                    ResolutionKind.Proved)))));
}
