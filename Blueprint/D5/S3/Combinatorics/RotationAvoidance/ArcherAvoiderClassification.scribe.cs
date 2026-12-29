using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherAvoiderClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The inversion neighborhoods of a 321 and 2143 avoider lead to a cut in positions or in values.",
        H("Two decompositions of circular 1432 avoiders"),
        Blocks(
            Node("word-inversion", "Inversions of an ordered word", "WordInversion",
                "In a word on linearly ordered positions and values, two positions form an inversion when the earlier position has the larger value.", DescribeRole.Definition),
            Node("upper-inversion-endpoints", "Upper inversion endpoints", "upperInversionEndpoints",
                "The upper endpoints are positions with a smaller value somewhere to their right.", DescribeRole.Definition),
            Node("lower-inversion-endpoints", "Lower inversion endpoints", "lowerInversionEndpoints",
                "The lower endpoints are positions with a larger value somewhere to their left.", DescribeRole.Definition),
            Node("inversion-neighborhood", "The inversion neighborhood of a position", "inversionNeighborhood",
                "The neighborhood of a position consists of later positions whose values are smaller than its value.", DescribeRole.Definition),
            Node("word-avoids-321", "Avoiding 321 in a word", "WordAvoids321",
                "A word avoids 321 if no three increasing positions carry strictly decreasing values.", DescribeRole.Definition),
            Node("word-avoids-2143", "Avoiding 2143 in a word", "WordAvoids2143",
                "A word avoids 2143 if it has no two inversions with both positions of the first before both positions of the second and both values of the first below both values of the second.", DescribeRole.Definition),
            Node("disjoint-inversion-endpoints", "The two endpoint sets are disjoint", "inversionEndpoints_disjoint",
                "In a word avoiding 321, a position cannot be both an upper and a lower inversion endpoint. Joining the two inversions at such a position would give a decreasing triple.", DescribeRole.Theorem),
            Node("increasing-upper-endpoints", "Upper endpoints increase", "strictMonoOn_upperInversionEndpoints",
                "In an injective word avoiding 321, the values at upper endpoints increase strictly with position. An inversion between two upper endpoints would make the later endpoint a lower endpoint as well.", DescribeRole.Theorem),
            Node("increasing-lower-endpoints", "Lower endpoints increase", "strictMonoOn_lowerInversionEndpoints",
                "In an injective word avoiding 321, the values at lower endpoints increase strictly with position. An inversion between two lower endpoints would make the earlier endpoint an upper endpoint as well.", DescribeRole.Theorem),
            Node("comparable-neighborhoods", "Inversion neighborhoods are nested", "inversionNeighborhoods_comparable",
                "In an injective word avoiding both patterns, the neighborhoods of any two positions are comparable by inclusion. If each neighborhood had a position absent from the other, the two source positions and the two exclusive neighbors would form 2143.", DescribeRole.Theorem),
            Node("inversion-cut", "A cut shared by every inversion", "inversion_cut_of_avoids321_2143",
                "For an injective word on finitely many positions that avoids both patterns and has an inversion, there is a cut that separates every inversion. "
                + "It either puts all upper endpoints strictly before the position cut and all lower endpoints at or after it, or puts all lower values strictly below the value cut and all upper values at or above it. "
                + "If neither cut were available, the extreme endpoints would give two incomparable neighborhoods.", DescribeRole.Theorem),
            Node("position-blocks", "Two increasing position blocks", "TwoIncreasingPositionBlocks",
                "A word of length n admits a cut from zero through n such that its positions before the cut and its positions at or after the cut each have strictly increasing values. Either block may be empty.", DescribeRole.Definition),
            Node("value-interval-shuffle", "A shuffle of increasing value intervals", "ShufflesIncreasingValueIntervals",
                "A word of length n admits a value cut from zero through n such that the subsequences below the cut and at or above it are each strictly increasing. In a permutation these subsequences list the two full value intervals.", DescribeRole.Definition),
            Node("position-block-cut-equivalence", "Position blocks and inversion cuts", "twoIncreasingPositionBlocks_iff_inversion_cut",
                "An injective word has two increasing position blocks exactly when a single cut from zero through its length puts the earlier endpoint of every inversion strictly before the cut and the later endpoint at or after it.", DescribeRole.Theorem),
            Node("value-shuffle-cut-equivalence", "Value shuffles and inversion cuts", "shufflesIncreasingValueIntervals_iff_inversion_cut",
                "An injective word shuffles two increasing value intervals exactly when a single cut from zero through its length puts the smaller value of every inversion strictly below the cut and the larger value at or above it.", DescribeRole.Theorem),
            Node("avoidance-classification", "Classification of 321 and 2143 avoiders", "avoids321_2143_iff_positionBlocks_or_valueShuffle",
                "An injective word of n positions and n available labels avoids both patterns exactly when it has two increasing position blocks or shuffles two increasing value intervals. The two descriptions may both hold. "
                + "With no inversions, the whole word is increasing. With an inversion, a shared cut gives one of the two descriptions, and either kind of cut rules out both forbidden patterns.", DescribeRole.Theorem),
            Node("minimum-rooted-classification", "Classification using positions after the minimum", "minimum_rooted_avoids321_2143_iff_positionBlocks_or_valueShuffle",
                "In a nonempty injective word starting at zero, avoidance of both patterns on the positive positions is equivalent to the position-block or value-shuffle description of the full word. Each forbidden pattern starts with the larger value of an inversion, so it cannot start at zero.", DescribeRole.Theorem),
            Node("circular-1432-classification", "Classification of circular 1432 avoiders", "avoids1432_iff_minimum_rooted_positionBlocks_or_valueShuffle",
                "A single cycle on a nonempty label set avoids 1432 in every rotation exactly when its word rooted at zero has two increasing position blocks or shuffles two increasing value intervals.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
