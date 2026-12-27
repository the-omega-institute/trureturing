using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class UnitGroupReadingsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula d = F.Id("d");
        Formula e = F.Id("e");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula K = F.Id("K");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula t = F.Id("t");
        Formula u = F.Id("u");
        Formula w = F.Id("w");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula z = F.Id("z");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The bi-invariant kernel on groups of unit rational quaternions, and the overlaps and reading differences that two of their points can have.",
            H("Readings on groups of unit rational quaternions"),
            Blocks(
                Paragraph(Text("a, b, t and d are rational numbers, given as fractions and compared by value. U(a, b) consists of the quaternions of norm one with rational coordinates and with i ^ 2 = -a, j ^ 2 = -b and i j = -j i. In the norm and in the inner product the four coordinates have the weights 1, a, b and a b. The operation is multiplication, and e is the unit. The kernel is K(x, y) = (1 + inner(x, y)) / 2.")),
                Paragraph(Text("biinvariant(K) means that K is symmetric, has values between 0 and 1, has the value 1 exactly at equal points, is positive semidefinite, and does not change when both points are multiplied by the same element on the left or on the right. Its quadratic forms are nonnegative over every commutative ring in the lowest universe with a compatible notion of nonnegative element and a map from the ratios; this is the meaning of positive semidefinite here.")),
                Law("kernel-on-unit-group", "kernel_on_unit_group", "The kernel on the group of unit quaternions",
                    All(
                        Vars(a, b),
                        If(
                            And(Lt(D(0), a), Lt(D(0), b)),
                            And(
                                C("group", C("U", a, b)), C("biinvariant", K),
                                Some(Vars(u, w), Ne(Times(u, w), Times(w, u))), Some(p, Eq(C("K", e, p), D(0)))))),
                    "The points u, w and p lie in U(a, b). The kernel vanishes at the unit and its negative.",
                    "This is Omega.UnitQuat.group_laws, Omega.RationalQuat.kernel_separated, Omega.RationalQuat.turns_not_commuting and Omega.RationalQuat.kernel_neg_one."),
                Law("kernel-is-quarter-norm", "kernel_is_quarter_norm", "The kernel as a quarter of a norm",
                    All(
                        Vars(a, b, x, y),
                        And(
                            Eq(C("quarter", C("norm", Plus(x, y))), C("K", x, y)),
                            Eq(C("quarter", C("norm", Minus(x, y))), Minus(D(1), C("K", x, y))))),
                    "x and y are unit quaternions for the weights a and b, which may be any rational numbers. quarter(u) is one quarter of u.",
                    "This is Omega.RationalQuat.kernel_eq_norm_add and Omega.RationalQuat.one_sub_kernel_eq_norm_sub."),
                Law("group-with-prescribed-readings", "group_with_prescribed_readings", "A group with prescribed overlap and reading difference",
                    All(
                        Vars(t, d),
                        If(
                            And(Le(D(0), t), Le(Times(d, d), Minus(D(1), t))),
                            Some(
                                Vars(a, b),
                                And(
                                    Lt(D(0), a), Lt(D(0), b), C("group", C("U", a, b)), C("biinvariant", K),
                                    Some(p, Eq(C("K", e, p), D(0))),
                                    Some(Vars(u, w), Ne(Times(u, w), Times(w, u))),
                                    Some(
                                        Vars(y, z),
                                        And(
                                            Eq(C("K", e, y), t), Eq(C("K", e, z), C("half", Plus(D(1), d))),
                                            Eq(C("K", y, z), C("half", Minus(D(1), d))))))))),
                    "The points p, u, w, y and z lie in U(a, b). The two readings K(e, z) and K(y, z) have the sum 1 and the difference d. half(u) is one half of u.",
                    "This is Omega.RationalQuat.exists_rational_group_kernel_with_readings."),
                Law("readings-exist-iff", "readings_exist_iff", "The attainable pairs of overlap and reading difference",
                    All(
                        Vars(t, d),
                        Same(
                            Some(
                                Vars(a, b, y, z),
                                And(
                                    Lt(D(0), a), Lt(D(0), b), Eq(C("K", e, y), t),
                                    Eq(C("K", e, z), C("half", Plus(D(1), d))),
                                    Eq(C("K", y, z), C("half", Minus(D(1), d))))),
                            And(Le(D(0), t), Le(Times(d, d), Minus(D(1), t))))),
                    "y and z lie in U(a, b). The equivalence concerns these groups and this kernel. It does not say which readings other groups or other kernels can have.",
                    "This is Omega.RationalQuat.exists_quaternion_overlap_contrast."),
                Law("quadratic-forms-nonnegative", "quadratic_forms_nonnegative", "Quadratic forms of the kernel over linearly ordered fields",
                    All(
                        Vars(a, b, n, x, w),
                        If(
                            And(Lt(D(0), a), Lt(D(0), b)),
                            Le(
                                D(0),
                                C(
                                    "sum", i, j, n,
                                    Times(Times(C("w", i), C("K", C("x", i), C("x", j))), C("w", j)))))),
                    "The coefficients w(i) lie in a field in the lowest universe with a linear order that has a Boolean test, and the values of the kernel are sent into this field as numerator times inverse of the denominator. The points x(i) lie in U(a, b), and the sum runs over all pairs i, j below n.",
                    "This is Omega.OrderedRingOps.Laws.quadraticForm_nonneg with Omega.FieldOps.Laws.ratioCast_isRingMap and Omega.RationalQuat.kernel_separated."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
