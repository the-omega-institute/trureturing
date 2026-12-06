using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class CollisionCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Ranks of difference rows determine the exact number of linear maps realizing a prescribed equality partition.",
            "unbounded-symbolic-proof",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.Enumerative.InclusionExclusion")),
        H("Counting linear maps with a prescribed equality pattern"),
        Blocks(
            Paragraph(Text("The counted maps go from a finite-dimensional ZMod 3 vector space E of dimension D to Fin n → ZMod 3.")),
            Node("annihilating-count", "natCard_annihilatingRows", "Counting maps that annihilate a set of rows", DescribeRole.Theorem,
                "If the span of the required zero rows has dimension r, there are 3^(n(D − r)) linear maps that send all those rows to zero. Each map factors through the quotient by the row span, whose dimension is D − r."),
            Node("avoiding-count", "natCard_annihilatingRows_avoiding", "Inclusion–exclusion for forbidden coincidences", DescribeRole.Theorem,
                "Impose a set Q of zero rows and index the rows that must have nonzero image by a finite set P. For each subset S of P, take the rank r(S) of Q together with the rows indexed by S. The integer cardinality is the sum over S of (−1)^|S| times 3^(n(D − r(S))). Repeated rows can occur at different indices."),
            Node("equality-pattern", "EqualityPattern", "Exact equality pattern", DescribeRole.Definition,
                "Given an indexed family of points, two point images agree under the linear map exactly when the two indices belong to the same block of the given setoid."),
            Node("rank-count", "patternRankCount", "Rank expression for a finite partition", DescribeRole.Definition,
                "For a finite index type, the zero rows are all point differences within blocks. The nonvanishing rows are differences of chosen representatives, indexed by all ordered pairs of distinct blocks. The integer expression sums the signed rank terms over subsets of these ordered pairs. Opposite orientations describe the same collision event."),
            Node("count-maps", "natCard_equalityPattern", "Exact number of realizing maps", DescribeRole.Theorem,
                "For a finite index type and a finite-dimensional E, the number of linear maps whose image equalities agree exactly with the partition, cast to the integers, equals the rank expression."),
            Node("rank-positivity", "patternRankCount_pos_iff", "Rank positivity characterizes realizability", DescribeRole.Theorem,
                "Under the same finiteness hypotheses, the rank expression is positive exactly when one linear map realizes the full equality pattern."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
