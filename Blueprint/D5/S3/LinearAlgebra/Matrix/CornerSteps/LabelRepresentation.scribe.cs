using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.CornerSteps;

internal sealed class LabelRepresentationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/CornerSteps/LabelRepresentation.";
    private static readonly LibraryNoteRef Wagner =
        LibraryNoteRef.Create("D5/L/Algebra/wagner1976leastdegree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A representation of the symmetric group of n+2 labels over the field with two elements that "
        + "contains the reductions of the corner steps, their transposes and the centre step.",
        H("The symmetric group of n+2 labels modulo two"),
        Blocks(
            Paragraph(
                Text("All rings are commutative. For a finite set "),
                M(F.Id("I")),
                Text(" and a ring "),
                M(F.Id("R")),
                Text(", "),
                M(Op("SL"), Underscore, Grp(F.Id("I")), Open, F.Id("R"), Close),
                Text(" is the group of matrices of determinant one with rows and columns indexed by "),
                M(F.Id("I")),
                Text(" and entries in "),
                M(F.Id("R")),
                Text(". For "),
                M(
                    F.Id("I"), Sp, Eq, Sp, OpenBrace, Sp, F.Id("i"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Sp, Mid,
                    Sp, D(1), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("n"), Sp, CloseBrace),
                Text(" it is written "),
                M(Op("SL"), Underscore, Grp(F.Id("n")), Open, F.Id("R"), Close),
                Text(". The unit vectors are "),
                M(F.Id("e"), Underscore, Grp(F.Id("i"))),
                Text(", the vector "),
                M(F.Id("u")),
                Text(" has all coordinates equal to "),
                M(D(1)),
                Text(", and "),
                M(F.Id("v"), Sp, Cdot, Sp, F.Id("w")),
                Text(" is the sum of the products "),
                M(F.Id("v"), Underscore, Grp(F.Id("i")), Sp, F.Id("w"), Underscore, Grp(F.Id("i"))),
                Text(". The entry "),
                M(DeltaLower, Underscore, Grp(F.Id("i"), Sp, F.Id("j"))),
                Text(" of the identity matrix is "),
                M(D(1)),
                Text(" for "),
                M(F.Id("i"), Sp, Eq, Sp, F.Id("j")),
                Text(" and "),
                M(D(0)),
                Text(" otherwise.")),
            Paragraph(
                Text("The corner step "),
                M(F.Id("C"), Underscore, Grp(F.Id("k"))),
                Text(" is the identity matrix of size "),
                M(F.Id("n")),
                Text(" with the entries of row "),
                M(F.Id("k")),
                Text(" replaced by ones. It replaces coordinate "),
                M(F.Id("k")),
                Text(" of a vector by the sum of all coordinates. If the columns of a matrix "),
                M(F.Id("g")),
                Text(" are vectors "),
                M(F.Id("v"), Underscore, Grp(D(1))),
                Text(" to "),
                M(F.Id("v"), Underscore, Grp(F.Id("n"))),
                Text(", then the columns of "),
                M(F.Id("g"), Sp, F.Id("C"), Underscore, Grp(F.Id("k"))),
                Text(" are "),
                M(F.Id("v"), Underscore, Grp(F.Id("k"))),
                Text(" and the sums "),
                M(F.Id("v"), Underscore, Grp(F.Id("k")), Sp, Plus, Sp, F.Id("v"), Underscore, Grp(F.Id("j"))),
                Text(" with "),
                M(F.Id("j"), Sp, Neq, Sp, F.Id("k")),
                Text(". In terms of the cone spanned by the vectors "),
                M(F.Id("v"), Underscore, Grp(F.Id("j"))),
                Text(", the step cuts off the corner at "),
                M(F.Id("v"), Underscore, Grp(F.Id("k"))),
                Text(" through the sums along the edges that leave this corner.")),
            Paragraph(
                Text("The field with two elements is "),
                M(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2))),
                Text(". For even "),
                M(F.Id("n")),
                Text(" take "),
                M(F.Id("n"), Sp, Plus, Sp, D(2)),
                Text(" labels, named "),
                M(D(0)),
                Text(", the numbers "),
                M(D(1)),
                Text(" to "),
                M(F.Id("n")),
                Text(", and "),
                M(Infty),
                Text(". The set of labels is "),
                M(Lambda, Underscore, Grp(F.Id("n"))),
                Text(" and "),
                M(Op("Sym"), Open, Lambda, Underscore, Grp(F.Id("n")), Close),
                Text(" is the group of its permutations. The transposition of two labels "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(" is "),
                M(Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(". The "),
                M(F.Id("n"), Sp, Plus, Sp, D(2)),
                Text(" labels carry "),
                M(D(2), Caret, Grp(F.Id("n"))),
                Text(" classes of even subsets modulo complements, and the group of permutations acts "
                    + "linearly on these classes. The representation below is this action in coordinates.")),
            Definition("centreStep", "The centre step", CentreStepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The matrix has zeros on the diagonal and ones elsewhere. It replaces each "
                        + "coordinate of a vector by the sum of the others. If the columns of "),
                    M(F.Id("g")),
                    Text(" are "),
                    M(F.Id("v"), Underscore, Grp(D(1))),
                    Text(" to "),
                    M(F.Id("v"), Underscore, Grp(F.Id("n"))),
                    Text(", then column "),
                    M(F.Id("j")),
                    Text(" of "),
                    M(F.Id("g"), Sp, F.Id("M"), Underscore, Grp(D(0))),
                    Text(" is the sum of the vectors "),
                    M(F.Id("v"), Underscore, Grp(F.Id("i"))),
                    Text(" with "),
                    M(F.Id("i"), Sp, Neq, Sp, F.Id("j")),
                    Text(". For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" these are the three sums along the edges, which span the piece that remains in "
                        + "the middle when the three corners are cut off."))),
            Definition("labelVec", "Vectors of the labels", LabelVecFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The vector "),
                    M(Varepsilon, Open, F.Id("a"), Close),
                    Text(" stands for the even subset "),
                    M(OpenBrace, Sp, D(0), Comma, Sp, F.Id("a"), Sp, CloseBrace),
                    Text(" of the labels."))),
            Definition("coordLabel", "The labels of the coordinates", CoordLabelFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The labels are stored as the numbers from "),
                    M(D(0)),
                    Text(" to "),
                    M(F.Id("n"), Sp, Plus, Sp, D(1)),
                    Text(". The label of coordinate "),
                    M(F.Id("k")),
                    Text(" is stored at position "),
                    M(F.Id("k")),
                    Text("."))),
            Definition("inftyLabel", "The last label", InftyLabelFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The label "),
                    M(Infty),
                    Text(" is stored at the last position."))),
            Definition("labelMatrix", "The matrix of a permutation", LabelMatrixFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A permutation sends the subset "),
                    M(OpenBrace, Sp, D(0), Comma, Sp, F.Id("j"), Sp, CloseBrace),
                    Text(" to "),
                    M(
                        OpenBrace, Sp, SigmaLower, Open, D(0), Close, Comma, Sp, SigmaLower, Open, F.Id("j"), Close,
                        Sp, CloseBrace),
                    Text(", which is the sum of "),
                    M(OpenBrace, Sp, D(0), Comma, Sp, SigmaLower, Open, D(0), Close, Sp, CloseBrace),
                    Text(" and "),
                    M(OpenBrace, Sp, D(0), Comma, Sp, SigmaLower, Open, F.Id("j"), Close, Sp, CloseBrace),
                    Text(". This gives the column "),
                    M(F.Id("j")),
                    Text(" of the matrix."))),
            Definition("labelRep", "The representation", LabelRepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The parity of "),
                    M(F.Id("n")),
                    Text(" is needed. For odd "),
                    M(F.Id("n")),
                    Text(" the matrix of the transposition "),
                    M(Open, D(0), Comma, Sp, Infty, Close),
                    Text(" has determinant "),
                    M(F.Id("n"), Sp, Minus, Sp, D(1), Sp, Eq, Sp, D(0)),
                    Text(" in "),
                    M(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2))),
                    Text("."))),
            Theorem("centreStep_mul_cornerStep", "The centre step and the transposes", CentreStepMulCornerStepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The identity holds for integral matrices and hence over every ring. Where "),
                    M(F.Id("M"), Underscore, Grp(D(0))),
                    Text(" is invertible it says that conjugation by the centre step turns a corner step "
                        + "into its transpose. Both sides equal "),
                    M(
                        F.Id("M"), Underscore, Grp(D(0)), Sp, Plus, Sp, Open, F.Id("u"), Sp, Minus, Sp, F.Id("e"),
                        Underscore, Grp(F.Id("k")), Close, Open, F.Id("u"), Sp, Minus, Sp, F.Id("e"), Underscore,
                        Grp(F.Id("k")), Close, Caret, Grp(F.Id("T"))),
                    Text(", because "),
                    M(F.Id("M"), Underscore, Grp(D(0))),
                    Text(" is symmetric and "),
                    M(
                        F.Id("M"), Underscore, Grp(D(0)), Sp, F.Id("e"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp,
                        F.Id("u"), Sp, Minus, Sp, F.Id("e"), Underscore, Grp(F.Id("k"))),
                    Text("."))),
            Theorem("labelRep_swap", "The four kinds of transpositions", LabelRepSwapFormula(), AssessedProvenance.FromRepo(Wagner),
                Paragraph(
                    Text("Here "),
                    M(Pi, Underscore, Grp(D(2))),
                    Text(" is the reduction modulo "),
                    M(D(2)),
                    Text(" and "),
                    M(F.Id("P"), Underscore, Grp(F.Id("i"), Sp, F.Id("j"))),
                    Text(" is the permutation matrix that exchanges the coordinates "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(". All generators that occur for the corner steps are thus transpositions of "
                        + "labels, and every transposition of two labels occurs. Relations such as "),
                    M(F.Id("C"), Underscore, Grp(F.Id("k")), Caret, Grp(D(2)), Sp, Equiv, Sp, D(1)),
                    Text(" modulo "),
                    M(D(2)),
                    Text(" become obvious.")),
                Paragraph(
                    Text("That the symmetric group on an even number of letters acts faithfully in this "
                        + "dimension over a field of characteristic two is classical. For more than six "
                        + "letters the cited paper shows that no faithful representation has smaller degree "
                        + "and that this one is unique."))),
            Theorem("labelRep_form", "The invariant form", LabelRepFormFormula(), AssessedProvenance.FromRepo(Wagner),
                Paragraph(
                    Text("The matrix "),
                    M(F.Id("M"), Underscore, Grp(D(0))),
                    Text(" therefore defines a nondegenerate alternating form on "),
                    M(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Caret, Grp(F.Id("n"))),
                    Text(", and the representation takes values in its symplectic group. On even subsets of "
                        + "the labels the form counts the elements of an intersection modulo "),
                    M(D(2)),
                    Text(".")),
                Paragraph(
                    Text("Over "),
                    M(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2))),
                    Text(" the value "),
                    M(F.Id("x"), Sp, Cdot, Sp, F.Id("M"), Underscore, Grp(D(0)), Sp, F.Id("x")),
                    Text(" is "),
                    M(
                        Open, F.Id("u"), Sp, Cdot, Sp, F.Id("x"), Close, Caret, Grp(D(2)), Sp, Minus, Sp, F.Id("x"),
                        Sp, Cdot, Sp, F.Id("x")),
                    Text(", which vanishes because every element of "),
                    M(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2))),
                    Text(" is its own square. The invariance is checked for the transpositions that move the "
                        + "label "),
                    M(D(0)),
                    Text(". For "),
                    M(Open, D(0), Comma, Sp, F.Id("k"), Close),
                    Text(" it is the relation "),
                    M(
                        F.Id("M"), Underscore, Grp(D(0)), Sp, F.Id("C"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp,
                        F.Id("C"), Underscore, Grp(F.Id("k")), Caret, Grp(F.Id("T")), Sp, F.Id("M"), Underscore,
                        Grp(D(0))),
                    Text(" together with "),
                    M(F.Id("C"), Underscore, Grp(F.Id("k")), Caret, Grp(D(2)), Sp, Equiv, Sp, D(1)),
                    Text(" modulo "),
                    M(D(2)),
                    Text("."))),
            Theorem("labelRep_injective_iff_and_range_eq_top_iff", "Faithfulness and properness", LabelRepInjectiveIffAndRangeEqTopIffFormula(), AssessedProvenance.FromRepo(Wagner),
                Paragraph(
                    Text("For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(2)),
                    Text(" the symmetric group on four labels maps onto "),
                    M(Op("SL"), Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Close),
                    Text(", which has six elements. The kernel consists of the identity and the three "
                        + "products of two disjoint transpositions. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(4)),
                    Text(" the image has "),
                    M(D(7, 2, 0)),
                    Text(" elements in a group of order "),
                    M(D(2, 0, 1, 6, 0)),
                    Text(".")),
                Paragraph(
                    Text("Suppose that "),
                    M(F.Id("A"), Open, SigmaLower, Close),
                    Text(" is the identity. Then "),
                    M(
                        Varepsilon, Open, F.Id("a"), Close, Sp, Eq, Sp, Varepsilon, Open, SigmaLower, Open, D(0),
                        Close, Close, Sp, Plus, Sp, Varepsilon, Open, SigmaLower, Open, F.Id("a"), Close, Close),
                    Text(" for every label "),
                    M(F.Id("a")),
                    Text(". For "),
                    M(F.Id("n"), Sp, Geq, Sp, D(4)),
                    Text(" the sum of two different nonzero vectors "),
                    M(Varepsilon, Open, F.Id("b"), Close),
                    Text(" and "),
                    M(Varepsilon, Open, F.Id("c"), Close),
                    Text(" is not one of the vectors "),
                    M(Varepsilon, Open, F.Id("a"), Close),
                    Text(". This forces "),
                    M(SigmaLower, Open, D(0), Close, Sp, Eq, Sp, D(0)),
                    Text(", and then "),
                    M(SigmaLower),
                    Text(" fixes every label. The transvection "),
                    M(
                        F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open, D(1), Close, Sp, Eq, Sp, D(1), Sp,
                        Plus, Sp, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, F.Id("e"), Underscore, Grp(F.Id("j")),
                        Caret, Grp(F.Id("T"))),
                    Text(" does not preserve the invariant form for "),
                    M(F.Id("n"), Sp, Geq, Sp, D(3)),
                    Text(", so it is not in the image."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "corner-steps-label-representation-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula CentreStepFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("R"), Sp, Op("ring"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro,
            Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("n"), Sp,
            Land, Sp, D(1), Sp, Leq, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("n"), Sp, Implies, Sp, Open, F.Id("M"),
            Underscore, Grp(D(0)), Close, Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, Eq, Sp, D(1), Sp, Minus, Sp,
            DeltaLower, Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, InMacro, Sp, F.Id("R"));

    private static Formula LabelVecFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Varepsilon, Open,
            D(0), Close, Sp, Eq, Sp, D(0), Sp, InMacro, Sp, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Caret,
            Grp(F.Id("n")), Sp, Land, Sp, Varepsilon, Open, Infty, Close, Sp, Eq, Sp, F.Id("u"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Caret, Grp(F.Id("n")), Sp, Land, Sp, Forall, Sp, F.Id("k"),
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp, Leq, Sp,
            F.Id("n"), Sp, Implies, Sp, Varepsilon, Open, F.Id("k"), Close, Sp, Eq, Sp, F.Id("e"), Underscore,
            Grp(F.Id("k")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Caret, Grp(F.Id("n")));

    private static Formula CoordLabelFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp,
            Leq, Sp, F.Id("n"), Sp, Implies, Sp, Op("position"), Open, F.Id("k"), Close, Sp, Eq, Sp, F.Id("k"));

    private static Formula InftyLabelFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Op("position"), Open,
            Infty, Close, Sp, Eq, Sp, F.Id("n"), Sp, Plus, Sp, D(1));

    private static Formula LabelMatrixFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            SigmaLower, Sp, InMacro, Sp, Op("Sym"), Open, Lambda, Underscore, Grp(F.Id("n")), Close, Comma, Sp, Quad,
            Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad,
            Sp, D(1), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("n"), Sp, Land, Sp, D(1), Sp, Leq, Sp, F.Id("j"), Sp,
            Leq, Sp, F.Id("n"), Sp, Implies, Sp, F.Id("A"), Open, SigmaLower, Close, Underscore, Grp(F.Id("i"), Sp,
            F.Id("j")), Sp, Eq, Sp, Varepsilon, Open, SigmaLower, Open, D(0), Close, Close, Underscore,
            Grp(F.Id("i")), Sp, Plus, Sp, Varepsilon, Open, SigmaLower, Open, F.Id("j"), Close, Close, Underscore,
            Grp(F.Id("i")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)));

    private static Formula LabelRepFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, D(2), Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("A"),
            Sp, Colon, Sp, Op("Sym"), Open, Lambda, Underscore, Grp(F.Id("n")), Close, Sp, To, Sp, Op("SL"),
            Underscore, Grp(F.Id("n")), Open, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Close, Sp,
            Op("homomorphism"), Comma, Sp, Quad, Sp, SigmaLower, Sp, Mapsto, Sp, F.Id("A"), Open, SigmaLower, Close);

    private static Formula CentreStepMulCornerStepFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp,
            Leq, Sp, F.Id("n"), Sp, Implies, Sp, F.Id("M"), Underscore, Grp(D(0)), Sp, F.Id("C"), Underscore,
            Grp(F.Id("k")), Sp, Eq, Sp, F.Id("C"), Underscore, Grp(F.Id("k")), Caret, Grp(F.Id("T")), Sp, F.Id("M"),
            Underscore, Grp(D(0)));

    private static Formula LabelRepSwapFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, D(2), Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open,
            Forall, Sp, F.Id("k"), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp, Leq, Sp, F.Id("n"), Sp,
            Implies, Sp, F.Id("A"), Open, Open, D(0), Comma, Sp, F.Id("k"), Close, Close, Sp, Eq, Sp, Pi, Underscore,
            Grp(D(2)), Open, F.Id("C"), Underscore, Grp(F.Id("k")), Close, Close, Sp, Land, Sp, Open, Forall, Sp,
            F.Id("k"), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp, Leq, Sp, F.Id("n"), Sp, Implies, Sp,
            F.Id("A"), Open, Open, F.Id("k"), Comma, Sp, Infty, Close, Close, Sp, Eq, Sp, Pi, Underscore, Grp(D(2)),
            Open, F.Id("C"), Underscore, Grp(F.Id("k")), Caret, Grp(F.Id("T")), Close, Close, Sp, Land, Sp, F.Id("A"),
            Open, Open, D(0), Comma, Sp, Infty, Close, Close, Sp, Eq, Sp, F.Id("M"), Underscore, Grp(D(0)), Sp, Land,
            Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("i"), Sp,
            Leq, Sp, F.Id("n"), Sp, Land, Sp, D(1), Sp, Leq, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("n"), Sp, Implies, Sp,
            F.Id("A"), Open, Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Close, Sp, Eq, Sp, F.Id("P"), Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")));

    private static Formula LabelRepFormFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, D(2), Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open,
            Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Caret,
            Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("x"), Sp, Cdot, Sp, F.Id("M"), Underscore, Grp(D(0)), Sp,
            F.Id("x"), Sp, Eq, Sp, D(0), Close, Sp, Land, Sp, Op("det"), Sp, F.Id("M"), Underscore, Grp(D(0)), Sp, Eq,
            Sp, D(1), Sp, Land, Sp, Forall, Sp, SigmaLower, Sp, InMacro, Sp, Op("Sym"), Open, Lambda, Underscore,
            Grp(F.Id("n")), Close, Comma, Sp, Quad, Sp, F.Id("A"), Open, SigmaLower, Close, Caret, Grp(F.Id("T")), Sp,
            F.Id("M"), Underscore, Grp(D(0)), Sp, F.Id("A"), Open, SigmaLower, Close, Sp, Eq, Sp, F.Id("M"),
            Underscore, Grp(D(0)));

    private static Formula LabelRepInjectiveIffAndRangeEqTopIffFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, D(2), Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open,
            F.Id("A"), Sp, Op("injective"), Sp, Iff, Sp, D(4), Sp, Leq, Sp, F.Id("n"), Close, Sp, Land, Sp, Open,
            F.Id("A"), Open, Op("Sym"), Open, Lambda, Underscore, Grp(F.Id("n")), Close, Close, Sp, Eq, Sp, Op("SL"),
            Underscore, Grp(F.Id("n")), Open, Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)), Close, Sp, Iff, Sp,
            F.Id("n"), Sp, Leq, Sp, D(2), Close);
}
