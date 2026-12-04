using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TernaryDoubleCover;

internal sealed class LowerBoundSixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/white2026doublecovers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The 64-box lower bound in dimension six",
        H("The 64-box lower bound in dimension six"),
        Blocks(
            Paragraph(Text("Write xₖ for the number of occurrences with k two-element sides. Counting volume gives 1458 total incidences. Under the assumption of at most 63 occurrences, White's inequality gives 110x₀ + 86x₁ + 56x₂ + 24x₃ + 32x₆ ≤ 603. The budget gives x₀ ≤ 5, and signed incidence modulo four makes x₀ even, leaving 0, 2 or 4. Coordinate avoidance excludes the point-free profiles and the two-point profile with no one-test boxes. For the remaining profiles, choose a coordinate line on which every low box has a singleton side in the varying coordinate and the active two-test count is constant. The three signed low-box color bins must each be 2 modulo 4, so their total unsigned weight is at least six. The profile cost budget and the color choices bound that weight below six. Indexing the entries of a list representative of a multiset preserves both its cardinality and every containment count. The 64-box proof follows the prior symbolic signed-incidence and avoidance argument, using a three-bin line argument for the last two- and four-point profiles. This proves the six-dimensional case of White's ternary exact double-cover conjecture. White's 81-box construction gives the upper end of the interval 64 to 81 for the minimum.")),
            Node("f6_ge_64", "Indexed exact double covers",
                "For every finite index type and family of proper boxes in the ternary six-cube, exact double coverage implies that the index type has at least 64 elements.", DescribeRole.Theorem),
            Node("multiset_f6_ge_64", "Multiset exact double covers",
                "For every finite multiset of proper boxes in the ternary six-cube, if each point belongs to exactly two occurrences, the multiset cardinality is at least 64.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("white-2026-ternary-six-cube-double-covers"),
                    ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/BoxModel")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/PlaneRigidity")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/WhiteInequality")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence"))]));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("lower-bound-six-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);
}
