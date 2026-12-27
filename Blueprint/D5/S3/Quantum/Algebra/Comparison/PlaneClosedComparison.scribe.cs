using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Comparison;

internal sealed class PlaneClosedComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/Comparison/PlaneClosedComparison.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Points that can be compared in pairs, together with a rule for moving a comparison from "
            + "one place to another, form a group as soon as a base point is chosen. If the comparison "
            + "is complete, connected and of finite rank and the Lie algebra of this group is "
            + "plane-closed, then the group is commutative, or consists of the unit quaternions, or "
            + "consists of the rotations of three-space.",
        H("Comparison structures with plane-closed Lie algebra"),
        Blocks(
            Paragraph(
                Text("Consider the possible orientations of a rigid body in space. No orientation is "
                    + "preferred, but two of them can be compared, and the rotation that leads from one "
                    + "to another can be applied to a third one. This is the situation described by a "
                    + "comparison structure. It consists of a set "),
                M(F.Id("M")),
                Text(", of a map that assigns to three points "),
                M(F.Id("x")),
                Text(", "),
                M(F.Id("y")),
                Text(", "),
                M(F.Id("z")),
                Text(" a fourth point "),
                M(OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket),
                Text(", and of a number "),
                M(Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close),
                Text(" for every pair. The point "),
                M(OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket),
                Text(" is the result of applying to "),
                M(F.Id("z")),
                Text(" the step from "),
                M(F.Id("y")),
                Text(" to "),
                M(F.Id("x")),
                Text(". The laws are "),
                M(OpenBracket, F.Id("x"), Comma, F.Id("x"), Comma, F.Id("z"), CloseBracket, Eq, F.Id("z")),
                Text(", "),
                M(OpenBracket, F.Id("x"), Comma, F.Id("z"), Comma, F.Id("z"), CloseBracket, Eq, F.Id("x")),
                Text(" and "),
                M(
                    OpenBracket, OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket,
                    Comma, F.Id("u"), Comma, F.Id("v"), CloseBracket, Eq, OpenBracket, F.Id("x"), Comma,
                    F.Id("y"), Comma, OpenBracket, F.Id("z"), Comma, F.Id("u"), Comma, F.Id("v"), CloseBracket,
                    CloseBracket),
                Text(". The number "),
                M(Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close),
                Text(" is called the reading. It is symmetric, not negative and equal to one exactly "
                    + "for equal points. It satisfies "),
                M(
                    Kappa, Open, OpenBracket, F.Id("u"), Comma, F.Id("v"), Comma, F.Id("x"), CloseBracket,
                    Comma, OpenBracket, F.Id("u"), Comma, F.Id("v"), Comma, F.Id("y"), CloseBracket, Close, Eq,
                    Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close),
                Text(" and "),
                M(
                    Kappa, Open, OpenBracket, F.Id("x"), Comma, F.Id("u"), Comma, F.Id("v"), CloseBracket,
                    Comma, OpenBracket, F.Id("y"), Comma, F.Id("u"), Comma, F.Id("v"), CloseBracket, Close, Eq,
                    Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close),
                Text(". For finitely many points the matrix of their mutual readings is positive "
                    + "semidefinite. "),
                Ref("D5/S3/Quantum/AURICOmega/TernaryComparisonGroup.TernaryComparison")),
            Paragraph(
                Text("A base point "),
                M(F.Id("o")),
                Text(" turns "),
                M(F.Id("M")),
                Text(" into a group with the product "),
                M(
                    F.Id("x"), F.Id("y"), Eq, OpenBracket, F.Id("x"), Comma, F.Id("o"), Comma, F.Id("y"),
                    CloseBracket),
                Text(" and the identity "),
                M(F.Id("o")),
                Text(". This group is written "),
                M(F.Id("M"), Underscore, Grp(F.Id("o"))),
                Text(". It carries the topology in which points are close when their reading is close "
                    + "to one. Three conditions make the structure finite-dimensional and connected. The "
                    + "structure is reading-complete if every sequence with mutual readings tending to "
                    + "one has a limit. "),
                Ref("D5/S3/Quantum/AURICOmega/TernaryComparisonIsomorphism.ReadingComplete"),
                Text(" It is chain-connected if any two points are joined by finite chains with "
                    + "readings as close to one as desired. It has a feature rank "),
                M(F.Id("r")),
                Text(" if the reading is the inner product of vectors assigned to the points in "),
                M(F.Id("r")),
                Text("-dimensional space.")),
            Paragraph(
                Text("The structure is noncommutative if "),
                M(
                    OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket, Sp, Neq, Sp,
                    OpenBracket, F.Id("z"), Comma, F.Id("y"), Comma, F.Id("x"), CloseBracket),
                Text(" for some points. The Lie algebra of "),
                M(F.Id("M"), Underscore, Grp(F.Id("o"))),
                Text(" is computed in a continuous injective homomorphism "),
                M(SigmaLower),
                Text(" into the invertible elements "),
                M(F.Id("A"), Caret, Grp(Sp, Times, Sp)),
                Text(" of a real Banach algebra and is written "),
                M(Op("Lie"), Open, SigmaLower, Close),
                Text(". "),
                Ref("D5/S3/Quantum/Analysis/LinearGroups/OneParameterGenerators.generatorSubalgebra"),
                Text(" The sign "),
                M(Sim),
                Text(" between groups means an isomorphism that is also a homeomorphism, and "),
                M(Mathbb, Grp(F.Id("S")), Caret, Grp(D(3))),
                Text(" is the group of unit quaternions.")),
            Theorem("plane-closed-comparison-compact-connected-group",
                "compact_connected_group", "The group is a compact connected matrix group",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("M"), Colon, Op("Type"), Close, Open, F.Id("C"), Colon,
                        Op("TernaryComparison"), Open, F.Id("M"), Close, Close, Comma, SemiSpace,
                        Op("ReadingComplete"), Open, F.Id("C"), Close, Sp, Rightarrow, Sp, Op("ChainConnected"),
                        Open, F.Id("C"), Close, Sp, Rightarrow, Sp, Forall, Open, F.Id("r"), Colon, Mathbb,
                        Grp(F.Id("N")), Close, Comma, SemiSpace, Op("HasFeatureRank"), Open, F.Id("C"), Comma,
                        F.Id("r"), Close, Sp, Rightarrow, Sp, Forall, Open, F.Id("o"), Colon, F.Id("M"), Close,
                        Comma),
                    Row(1,
                        Op("IsTopologicalGroup"), Open, F.Id("M"), Underscore, Grp(F.Id("o")), Close, Sp, Land,
                        Sp, Op("CompactSpace"), Open, F.Id("M"), Underscore, Grp(F.Id("o")), Close, Sp, Land,
                        Sp, Op("ConnectedSpace"), Open, F.Id("M"), Underscore, Grp(F.Id("o")), Close),
                    Row(1,
                        Land, Sp, Exists, Open, F.Id("n"), Colon, Mathbb, Grp(F.Id("N")), Close, Comma,
                        SemiSpace, F.Id("n"), Sp, Leq, Sp, F.Id("r"), Sp, Land, Sp, Exists, Open, Rho, Colon,
                        Op("Hom"), Open, F.Id("M"), Underscore, Grp(F.Id("o")), Comma, Op("O"), Open, F.Id("n"),
                        Close, Close, Close, Comma, SemiSpace, Op("IsClosedEmbedding"), Open, Rho, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("O"), Open, F.Id("n"), Close),
                    Text(" is the group of orthogonal "),
                    M(F.Id("n"), Sp, Times, Sp, F.Id("n")),
                    Text(" matrices. The group "),
                    M(F.Id("M"), Underscore, Grp(F.Id("o"))),
                    Text(" is therefore isomorphic to a closed subgroup of "),
                    M(Op("O"), Open, F.Id("n"), Close),
                    Text(", which is a compact Lie group. The size "),
                    M(F.Id("n")),
                    Text(" can be chosen at most equal to "),
                    M(F.Id("r")),
                    Text(".")),
                Paragraph(
                    Text("The feature vectors of the points lie on a sphere, because "),
                    M(Kappa, Open, F.Id("x"), Comma, F.Id("x"), Close, Eq, D(1)),
                    Text(". The group acts on them by isometries of their span, and this gives "),
                    M(Rho),
                    Text(". So "),
                    M(F.Id("n")),
                    Text(" is the dimension of this span. Completeness of the reading makes the set of "
                        + "feature vectors closed in the sphere, so it is compact. Chains with readings "
                        + "close to one prevent it from splitting into two closed parts.")),
                Paragraph(
                    Text("Completeness is needed. Take the real numbers with "),
                    M(
                        OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket, Eq, F.Id("x"),
                        Minus, F.Id("y"), Plus, F.Id("z")),
                    Text(" and "),
                    M(
                        Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, Open, D(2), Plus, Op("cos"), Open,
                        F.Id("x"), Minus, F.Id("y"), Close, Plus, Op("cos"), Open, Sqrt, Grp(D(2)), Open,
                        F.Id("x"), Minus, F.Id("y"), Close, Close, Close, Slash, D(4)),
                    Text(". All other hypotheses hold. The points form a dense line in a torus, and the "
                        + "group is not compact."))),
            Theorem("plane-closed-comparison-comparison-planeclosed-iff",
                "comparison_planeClosed_iff", "Three possibilities",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("M"), Colon, Op("Type"), Close, Open, F.Id("C"), Colon,
                        Op("TernaryComparison"), Open, F.Id("M"), Close, Close, Comma, SemiSpace,
                        Op("ReadingComplete"), Open, F.Id("C"), Close, Sp, Rightarrow, Sp, Op("ChainConnected"),
                        Open, F.Id("C"), Close, Sp, Rightarrow, Sp, Forall, Open, F.Id("r"), Colon, Mathbb,
                        Grp(F.Id("N")), Close, Comma, SemiSpace, Op("HasFeatureRank"), Open, F.Id("C"), Comma,
                        F.Id("r"), Close, Sp, Rightarrow, Sp, Forall, Open, F.Id("o"), Colon, F.Id("M"), Close,
                        Comma),
                    Row(0,
                        Forall, Open, F.Id("A"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("NormedRing"), Open, F.Id("A"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("NormedAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("A"), Close,
                        CloseBracket, Comma, SemiSpace, OpenBracket, Op("CompleteSpace"), Open, F.Id("A"),
                        Close, CloseBracket, Comma),
                    Row(0,
                        Forall, Open, SigmaLower, Colon, Op("Hom"), Open, F.Id("M"), Underscore, Grp(F.Id("o")),
                        Comma, F.Id("A"), Caret, Grp(Sp, Times, Sp), Close, Close, Comma, SemiSpace,
                        Op("Continuous"), Open, SigmaLower, Close, Sp, Rightarrow, Sp, Op("Injective"), Open,
                        SigmaLower, Close, Sp, Rightarrow),
                    Row(1,
                        Open, Op("PlaneClosed"), Open, Mathbb, Grp(F.Id("R")), Comma, Op("Lie"), Open,
                        SigmaLower, Close, Close, Sp, Leftrightarrow, Sp, Open, Forall, Open, F.Id("x"), Comma,
                        F.Id("y"), Comma, F.Id("z"), Colon, F.Id("M"), Close, Comma, SemiSpace, OpenBracket,
                        F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket, Eq, OpenBracket, F.Id("z"),
                        Comma, F.Id("y"), Comma, F.Id("x"), CloseBracket, Close, Sp, Lor, Sp, F.Id("M"),
                        Underscore, Grp(F.Id("o")), Sp, Sim, Sp, Mathbb, Grp(F.Id("S")), Caret, Grp(D(3)), Sp,
                        Lor, Sp, F.Id("M"), Underscore, Grp(F.Id("o")), Sp, Sim, Sp, Op("SO"), Open, D(3),
                        Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The first alternative says that the structure is commutative. The property "),
                    M(Op("PlaneClosed")),
                    Text(" says that the span of "),
                    M(F.Id("X")),
                    Text(", "),
                    M(F.Id("Y")),
                    Text(" and "),
                    M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                    Text(" is a subalgebra for all "),
                    M(F.Id("X")),
                    Text(" and "),
                    M(F.Id("Y")),
                    Text(". "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/Classification.PlaneClosed"),
                    Text(" A homomorphism "),
                    M(SigmaLower),
                    Text(" as in the statement always exists, by the preceding theorem. The result "
                        + "follows from the corresponding statement about connected groups of orthogonal "
                        + "matrices. "),
                    Ref("D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups.planeClosed_group_tfae")),
                Paragraph(
                    Text("The condition on chains is needed. For example, take the six permutations of "
                        + "three objects with "),
                    M(
                        OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket, Eq, F.Id("x"),
                        F.Id("y"), Caret, Grp(Minus, D(1)), F.Id("z")),
                    Text(" and with "),
                    M(Kappa, Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, D(0)),
                    Text(" for different permutations. This structure is reading-complete and has "
                        + "feature rank six. Its Lie algebra is zero and therefore plane-closed, but the "
                        + "group is not commutative and is finite. The structure is not chain-connected."))),
            Theorem("plane-closed-comparison-central-involution-of-unique-reading",
                "central_involution_of_unique_reading", "A unique opposite point excludes the rotation group",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("M"), Colon, Op("Type"), Close, Open, F.Id("C"), Colon,
                        Op("TernaryComparison"), Open, F.Id("M"), Close, Close, Open, F.Id("o"), Comma,
                        F.Id("z"), Colon, F.Id("M"), Close, Comma, SemiSpace, F.Id("z"), Sp, Neq, Sp, F.Id("o"),
                        Sp, Rightarrow, Sp, Open, Forall, Open, F.Id("y"), Colon, F.Id("M"), Close, Comma,
                        SemiSpace, Kappa, Underscore, Grp(F.Id("C")), Open, F.Id("o"), Comma, F.Id("y"), Close,
                        Eq, Kappa, Underscore, Grp(F.Id("C")), Open, F.Id("o"), Comma, F.Id("z"), Close, Sp,
                        Rightarrow, Sp, F.Id("y"), Eq, F.Id("z"), Close, Sp, Rightarrow),
                    Row(1,
                        F.Id("z"), F.Id("z"), Eq, F.Id("o"), Sp, Land, Sp, Open, Forall, Open, F.Id("g"), Colon,
                        F.Id("M"), Close, Comma, SemiSpace, F.Id("g"), F.Id("z"), Eq, F.Id("z"), F.Id("g"),
                        Close, Sp, Land, Sp, Neg, Exists, Open, F.Id("e"), Colon, Op("MulEquiv"), Open,
                        F.Id("M"), Underscore, Grp(F.Id("o")), Comma, Op("SO"), Open, D(3), Close, Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The products are those of the group "),
                    M(F.Id("M"), Underscore, Grp(F.Id("o"))),
                    Text(". The set "),
                    M(
                        Op("MulEquiv"), Open, F.Id("M"), Underscore, Grp(F.Id("o")), Comma, Op("SO"), Open,
                        D(3), Close, Close),
                    Text(" consists of all isomorphisms of groups, and nothing is required about the "
                        + "topology. The hypothesis says that "),
                    M(F.Id("z")),
                    Text(" is the only point with its reading to the base point. Completeness, "
                        + "connectedness and finite rank are not assumed.")),
                Paragraph(
                    Text("The reading does not change when both points are multiplied by the same "
                        + "element, on the left or on the right. So "),
                    M(F.Id("g"), F.Id("z"), F.Id("g"), Caret, Grp(Minus, D(1))),
                    Text(" has the same reading to "),
                    M(F.Id("g"), F.Id("o"), F.Id("g"), Caret, Grp(Minus, D(1)), Eq, F.Id("o")),
                    Text(" as "),
                    M(F.Id("z")),
                    Text(", and "),
                    M(
                        Kappa, Open, F.Id("o"), Comma, F.Id("z"), Caret, Grp(Minus, D(1)), Close, Eq, Kappa,
                        Open, F.Id("z"), Comma, F.Id("o"), Close),
                    Text(". By the hypothesis "),
                    M(F.Id("g"), F.Id("z"), F.Id("g"), Caret, Grp(Minus, D(1)), Eq, F.Id("z")),
                    Text(" and "),
                    M(F.Id("z"), Caret, Grp(Minus, D(1)), Eq, F.Id("z")),
                    Text(". In the rotation group only the identity commutes with everything, so there "
                        + "is no such "),
                    M(F.Id("z")),
                    Text(".")),
                Paragraph(
                    Text("The theorem applies when every point has exactly one opposite point, that is, "
                        + "one point with reading zero. Then the rotation group cannot occur in the "
                        + "preceding theorem. The unit quaternions with the reading "),
                    M(Open, D(1), Plus, Langle, Sp, F.Id("x"), Comma, F.Id("y"), Rangle, Close, Slash, D(2)),
                    Text(" are an example, with "),
                    M(F.Id("o"), Eq, D(1)),
                    Text(" and "),
                    M(F.Id("z"), Eq, Minus, D(1)),
                    Text("."))),
            Theorem("plane-closed-comparison-su2-and-so3-occur",
                "su2_and_so3_occur", "Both noncommutative groups occur",
                Rows(
                    Row(0,
                        Open, Exists, Open, F.Id("N"), Colon, Op("Type"), Close, Open, F.Id("C"), Colon,
                        Op("TernaryComparison"), Open, F.Id("N"), Close, Close, Comma, SemiSpace,
                        Op("ReadingComplete"), Open, F.Id("C"), Close, Sp, Land, Sp, Op("ChainConnected"), Open,
                        F.Id("C"), Close),
                    Row(2,
                        Land, Sp, Open, Exists, Open, F.Id("r"), Colon, Mathbb, Grp(F.Id("N")), Close, Comma,
                        SemiSpace, Op("HasFeatureRank"), Open, F.Id("C"), Comma, F.Id("r"), Close, Close, Sp,
                        Land, Sp, Op("Noncommutative"), Open, F.Id("C"), Close),
                    Row(2,
                        Land, Sp, Open, Forall, Open, F.Id("x"), Colon, F.Id("N"), Close, Comma, SemiSpace,
                        Exists, Bang, Open, F.Id("y"), Colon, F.Id("N"), Close, Comma, SemiSpace, Kappa,
                        Underscore, Grp(F.Id("C")), Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, D(0), Close),
                    Row(2,
                        Land, Sp, Forall, Open, F.Id("o"), Colon, F.Id("N"), Close, Comma, SemiSpace, Exists,
                        Open, F.Id("e"), Colon, F.Id("N"), Underscore, Grp(F.Id("o")), Sp, Sim, Sp, Mathbb,
                        Grp(F.Id("S")), Caret, Grp(D(3)), Close, Comma, SemiSpace, Forall, Open, F.Id("x"),
                        Comma, F.Id("y"), Colon, F.Id("N"), Close, Comma, SemiSpace, Kappa, Underscore,
                        Grp(F.Id("C")), Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, Frac, Grp(D(1), Plus,
                        Langle, Sp, F.Id("e"), Open, F.Id("x"), Close, Comma, F.Id("e"), Open, F.Id("y"), Close,
                        Rangle), Grp(D(2)), Close),
                    Row(0,
                        Land, Sp, Open, Exists, Open, F.Id("N"), Colon, Op("Type"), Close, Open, F.Id("C"),
                        Colon, Op("TernaryComparison"), Open, F.Id("N"), Close, Close, Comma, SemiSpace,
                        Op("ReadingComplete"), Open, F.Id("C"), Close, Sp, Land, Sp, Op("ChainConnected"), Open,
                        F.Id("C"), Close),
                    Row(2,
                        Land, Sp, Open, Exists, Open, F.Id("r"), Colon, Mathbb, Grp(F.Id("N")), Close, Comma,
                        SemiSpace, Op("HasFeatureRank"), Open, F.Id("C"), Comma, F.Id("r"), Close, Close, Sp,
                        Land, Sp, Op("Noncommutative"), Open, F.Id("C"), Close),
                    Row(2,
                        Land, Sp, Open, Forall, Open, F.Id("x"), Colon, F.Id("N"), Close, Comma, SemiSpace,
                        Exists, Open, F.Id("y"), Comma, F.Id("z"), Colon, F.Id("N"), Close, Comma, SemiSpace,
                        F.Id("y"), Sp, Neq, Sp, F.Id("z"), Sp, Land, Sp, Kappa, Underscore, Grp(F.Id("C")),
                        Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, D(0), Sp, Land, Sp, Kappa, Underscore,
                        Grp(F.Id("C")), Open, F.Id("x"), Comma, F.Id("z"), Close, Eq, D(0), Close),
                    Row(2,
                        Land, Sp, Forall, Open, F.Id("o"), Colon, F.Id("N"), Close, Comma, SemiSpace, Exists,
                        Open, F.Id("e"), Colon, F.Id("N"), Underscore, Grp(F.Id("o")), Sp, Sim, Sp, Op("SO"),
                        Open, D(3), Close, Close, Comma, SemiSpace, Forall, Open, F.Id("x"), Comma, F.Id("y"),
                        Colon, F.Id("N"), Close, Comma, SemiSpace, Kappa, Underscore, Grp(F.Id("C")), Open,
                        F.Id("x"), Comma, F.Id("y"), Close, Eq, Frac, Grp(D(1), Plus, Op("tr"), Open, F.Id("e"),
                        Open, F.Id("x"), Close, F.Id("e"), Open, F.Id("y"), Close, Caret, Grp(Minus, D(1)),
                        Close), Grp(D(4)), Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The first structure consists of the unit quaternions with "),
                    M(
                        OpenBracket, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), CloseBracket, Eq, F.Id("x"),
                        F.Id("y"), Caret, Grp(Minus, D(1)), F.Id("z")),
                    Text(" and with the reading "),
                    M(Open, D(1), Plus, Langle, Sp, F.Id("x"), Comma, F.Id("y"), Rangle, Close, Slash, D(2)),
                    Text(". The point opposite to "),
                    M(F.Id("x")),
                    Text(" is "),
                    M(Minus, F.Id("x")),
                    Text(". The second structure consists of the unit quaternions modulo sign with the "
                        + "reading "),
                    M(Langle, Sp, F.Id("x"), Comma, F.Id("y"), Rangle, Caret, Grp(D(2))),
                    Text(". In terms of rotations this is the formula in the statement. "),
                    Ref("D5/S3/Geometry/Rotations/UnitQuaternionQuotients.exists_rotation_equiv"),
                    Text(" Two rotations have reading zero when they differ by a half turn, and there "
                        + "is a half turn about every axis.")),
                Paragraph(
                    Text("So neither of the two noncommutative possibilities can be removed, and the "
                        + "number of opposite points distinguishes the two structures.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/AURICOmega/TernaryComparisonGroup")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/AURICOmega/TernaryComparisonIsomorphism")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Quantum/Analysis/LinearGroups/PlaneClosedGroups")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
