using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class GroundedGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GroundedGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cauchy–Binet turns the sum of squared grounded incidence minors into a determinant on the punctured face "
        + "rectangle.",
        H("Grounded incidence minors and the face determinant"),
        Blocks(
            Node("live-face", "Remaining bounded faces", "LiveFace",
                "For a bounded face z, take the subtype of all bounded faces unequal to z.",
                DescribeRole.Definition),
            Node("grounded-incidence", "Signed grounded dual incidence", "groundedIncidence",
                "The integer matrix has rows indexed by black labels and columns indexed by live faces. A row "
                + "entry is the indicator that the column is the first dual endpoint minus the indicator that it "
                + "is the second. The exterior and z have no columns.",
                DescribeRole.Definition),
            Node("face-adjacent", "Unit face adjacency", "FaceAdjacent",
                "Two bounded faces are adjacent exactly when the sum of the natural distances between their row "
                + "coordinates and between their column coordinates is one.",
                DescribeRole.Definition),
            Node("inst-decidable-face-adjacent", "Decidable adjacency of faces", "instDecidableFaceAdjacent",
                "For any pair of bounded faces the unit-distance test gives a decision for FaceAdjacent.",
                DescribeRole.Definition),
            Node("punctured-grid", "Punctured face graph", "puncturedGrid",
                "For each z the simple graph on LiveFace z joins two vertices when their underlying face "
                + "indices satisfy FaceAdjacent.",
                DescribeRole.Definition),
            Node("inst-decidable-rel-live-face-adj-punctured-grid", "Decidable punctured face graph", "instDecidableRelLiveFaceAdjPuncturedGrid",
                "The adjacency relation of puncturedGrid z is decidable on every pair of live faces by testing "
                + "FaceAdjacent on their underlying indices.",
                DescribeRole.Definition),
            Node("square-labels", "Row sets of the required size", "SquareLabels",
                "For a hole z, take the finite subsets of black labels with cardinality equal to the number of "
                + "live faces.",
                DescribeRole.Definition),
            Node("grounded-minor", "Square grounded incidence minor", "groundedMinor",
                "Given a set S of the required size and bijective enumerations of S and of the live faces by "
                + "the same initial finite ordinal, take the integer submatrix of groundedIncidence z with those "
                + "rows and columns in the given orders.",
                DescribeRole.Definition),
            Node("grounded-minor-weight", "Squared determinant weight", "groundedMinorWeight",
                "For each square row set, take the square of the determinant of its grounded minor using the "
                + "canonical finite enumerations of the row set and the live faces.",
                DescribeRole.Definition),
            Node("grounded-minor-det-sq-eq-weight", "Squared weight is independent of enumerations", "groundedMinor_det_sq_eq_weight",
                "For every square row set and every pair of row and face enumerations used by groundedMinor, "
                + "its squared determinant equals groundedMinorWeight of the row set. Reindexing can change the "
                + "determinant by a sign, which disappears after squaring.",
                DescribeRole.Theorem),
            Node("sum-grounded-minor-weight-eq-det", "Sum of weights equals the grounded face determinant", "sum_groundedMinorWeight_eq_det",
                "For each hole z, sum groundedMinorWeight over every square row set. The result is the integer "
                + "determinant of four times the identity minus the adjacency matrix of puncturedGrid z. "
                + "Cauchy–Binet evaluates the sum as the grounded incidence Gram determinant. Each live face "
                + "contributes four diagonal incidences, and each shared side of adjacent live faces contributes "
                + "minus one off the diagonal.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
