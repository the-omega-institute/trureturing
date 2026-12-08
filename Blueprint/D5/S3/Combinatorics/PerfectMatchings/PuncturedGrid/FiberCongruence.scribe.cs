using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class FiberCongruenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The partition by dual labels expresses the board matching count modulo eight as twice a sum of squared grounded "
        + "incidence minors.",
        H("Matching fibers and squared dual minors"),
        Blocks(
            Node("bounded-faces-except-hole", "Bounded faces available to dual assignments", "BoundedFacesExceptHole",
                "For a fixed hole z, take the subtype of bounded face indices different from z.",
                DescribeRole.Definition),
            Node("primal-supported", "Supported bijections on complementary labels", "PrimalSupported",
                "For a finite set S of black labels, take the subtype of bijections from the labels in its "
                + "complement onto the primal vertices that send every label to one of its two primal endpoints.",
                DescribeRole.Definition),
            Node("dual-supported", "Supported bijections on dual labels", "DualSupported",
                "For a given hole z and finite set S of black labels, take the subtype of bijections from the "
                + "labels in S onto the bounded faces other than z that send each label to one of its two dual "
                + "endpoints.",
                DescribeRole.Definition),
            Node("square-labels", "Label sets of a square dual minor", "SquareLabels",
                "For each z, take the finite subsets of black labels of cardinality equal to the number of "
                + "bounded faces other than z.",
                DescribeRole.Definition),
            Node("grounded-minor", "Grounded minor for a matching fiber", "groundedMinor",
                "For a square label set S and bijective enumerations of its labels and of the bounded faces "
                + "other than z by the same initial finite ordinal, restrict the integer grounded incidence "
                + "matrix to those rows and columns in the given orders.",
                DescribeRole.Definition),
            Node("primal-nullity", "Primal nullity of a label set", "primalNullity",
                "For a square label set S, this is the dimension over the field with two elements of "
                + "EvenEdgesOn on the complement of S.",
                DescribeRole.Definition),
            Node("dual-nullity", "Dual nullity with the hole grounded", "dualNullity",
                "For a square label set S and hole z, this is the dimension over the field with two elements of "
                + "HoleFacePotentialKernel on S at z.",
                DescribeRole.Definition),
            Node("primal-alternate", "Alternate primal endpoint", "primalAlternate",
                "Relative to a reference supported primal bijection on the complement of S, each label's "
                + "alternate is the primal endpoint other than its reference value, encoded as an optional "
                + "vertex.",
                DescribeRole.Definition),
            Node("dual-alternate", "Alternate live dual endpoint", "dualAlternate",
                "Relative to a reference supported dual bijection on S, take the other dual endpoint at each "
                + "label when it is a bounded face distinct from z. The exterior or the deleted face gives none.",
                DescribeRole.Definition),
            Node("primal-matrix", "Square binary primal incidence", "primalMatrix",
                "Given a bijection from the primal index type to the complementary labels, index the rows by "
                + "this bijection and the columns by primal vertices. Each entry is the sum over the field with "
                + "two elements of the indicators that the column is the first or the second primal endpoint of "
                + "its row's label.",
                DescribeRole.Definition),
            Node("card-board-matching-mod-eq-two-sum-det-sq", "Matching count from the grounded row minors", "card_boardMatching_modEq_two_sum_det_sq",
                "Fix a hole z. Choose a bijective enumeration for every square set of dual labels S, one for "
                + "the remaining bounded faces, and a bijection from the primal vertices to the complementary "
                + "labels for each S. For every supported primal or dual reference bijection, assume there is an "
                + "equivalence from its binary incidence kernel to EvenEdgesOn on the complement of S or "
                + "HoleFacePotentialKernel on S at z, respectively. For every S, assume that dual nullity zero "
                + "forces every vector in the right kernel of its enumerated primal matrix to be constant, and "
                + "that dual nullity zero is equivalent to the binary reduction of its grounded minor having "
                + "nonzero determinant. Then the natural cardinality of the perfect matching subgraphs of "
                + "boardGraph z, cast to the integers, is congruent modulo eight to twice the sum over S of the "
                + "squares of the integer determinants of the enumerated grounded minors.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
