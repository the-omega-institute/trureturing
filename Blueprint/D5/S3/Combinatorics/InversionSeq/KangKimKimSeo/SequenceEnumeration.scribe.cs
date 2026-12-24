using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoSequenceEnumerationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marked avoiding inversion sequences have unsigned binomial labels and the two counts follow by cardinality.",
        H("Marked ranked sequences and unsigned labels"),
        Blocks(
            Node("rankedSequenceLabels", "Marked ranked sequences and unsigned labels",
                "For 0 < m, m ≤ n ≤ 2m and t ≤ n − m, the equivalence sends the fibre of rank t with a position in Fin(m + 1) to the surviving ranked labels. Both inverse laws are verified.", DescribeRole.Definition),
            Node("unrankedSequenceLabels", "Marked unranked sequences and unsigned labels",
                "For 0 < m and m ≤ n ≤ 2m, the equivalence sends the unranked fibre with a position in Fin(m + 1) to the surviving unranked labels.", DescribeRole.Definition),
            Node("sequenceLabelsEquiv", "Unsigned equivalence on every fibre",
                "For all natural n and m and each optional rank, the exact sequence fibre times Fin(m + 1) is equivalent to its unsigned label type. If any bound fails both fibres are empty. At n = m = 0, the rank-zero and unranked fibres are singletons and a positive-rank fibre is empty.", DescribeRole.Definition),
            Node("rankedSequenceCount", "Cardinality at a fixed rank",
                "Under m ≤ n ≤ 2m and t ≤ n − m, set L = n − m − t − 2j and U = n + m − t − j − 1. Sum choose(n − m + 1, j) times [(t + 1) choose(U, L) − 2 choose(U, L − 1)] for 0 ≤ j ≤ floor((n − m − t)/2). Multiply by choose(m + 1, 2m − n) and divide by m + 1. The L = 0 negative term is zero, and the origin gives one by the source convention choose(−1, 0) = 1.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kang-kim-kim-seo-2026-bijective-enumeration"),
                    ResolutionKind.Proved,
                    additionalMembers: [DeclarationHandle.Create(
                        "D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceCount")])),
            Node("unrankedSequenceCount", "Cardinality over all ranks",
                "Under m ≤ n ≤ 2m, sum choose(n − m + 1, j) times [choose(n + m − j, 2m + j) − choose(n + m − j, 2m + j + 1)] for 0 ≤ j ≤ floor((n − m)/2). Multiply by choose(m + 1, 2m − n) and divide by m + 1. The marked factor establishes exact division, and the unranked empty fibre has count one.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role, resolution);
}
