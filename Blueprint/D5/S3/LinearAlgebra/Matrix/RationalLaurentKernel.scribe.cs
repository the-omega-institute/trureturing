using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RationalLaurentKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RationalLaurentKernel";

    public DocumentDefinition Create()
    {
        Formula k = F.Id("k"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), w = F.Id("w");
        Formula i = F.Id("i"), j = F.Id("j"), n = F.Id("N"), one = D(1);
        Formula kernel = C("K", k, x, y);
        Formula units = And(LessEq(D(2), k), Equal(Size(x), one), Equal(Size(y), one));
        Formula pairs = Vars(k, x, y);
        Formula h = F.Id("h"), last = Minus(Times(D(2), k), one);
        Formula energy = C("E", k, C("weights", k), F.Id("node"), Times(D(2), k));
        Formula value = Seq(F.Minus, new Formula.Fraction(
            Times(C("e", k), Times(new Formula.Power(D(2), Times(D(2), Group(last))), Power(C("fact", last)))),
            Seq(Times(D(2), Group(Minus(k, one))), Sp, Cdot, Sp,
                Range(Prod, j, D(0), last), Group(Seq(one, Sp, F.Plus, Sp, Power(j))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Range, equality case, two-sided chord bounds, and Gram energy signs with an exact negative witness, for a rational Laurent kernel.",
            H("A Laurent kernel on the rational unit circle"),
            Blocks(
                Paragraph(Text("Nodes are complex numbers with rational real and imaginary parts, and a unit node has squared absolute value 1. For an integer k at least 2, put m = k - 1 and e = 1/(4(C(2k, k) - 1)), and write r = conj(x) y for two nodes x and y. The kernel K(k, x, y) is (2m + 2e + 2 Re(r) + 2 Re(r squared) + ... + 2 Re(r to the power m) - 2e Re(r to the power k)) divided by 4m. In the formal statements the order is k = n + 2 for a natural number n, nodes are the values of a sequence z, and equality of rational numbers is cross multiplication.")),
                Paragraph(Text("The energy E(k, w, z, N) of nodes z(0), ..., z(N - 1) with rational weights w is the sum of w(i) w(j) K(k, z(i), z(j)) over all i and j below N. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("laurent-kernel-range", "kernel_bounds", "The kernel takes values between zero and one",
                    All(pairs, If(units, And(LessEq(D(0), kernel), LessEq(kernel, one)))),
                    "Only the two nodes in question have to be unit nodes.",
                    "This is Omega.LagrangeSchur.RationalLaurentKernelRange.kernel_bounds."),
                Law("laurent-kernel-coercivity", "kernel_coercivity", "The defect controls the squared chord",
                    All(pairs, If(units, LessEq(Times(D(4), Size(Minus(one, Times(C("conj", x), y)))),
                        Times(D(5), Times(Group(Times(D(4), Group(Minus(k, one)))), Group(Minus(one, kernel))))))),
                    "For unit nodes the absolute value of 1 - conj(x) y is the length of the chord from x to y. The inequality therefore says that 1 - K is at least the squared chord divided by 5(k - 1). The formal statement says that the right side minus the left side is a nonnegative fraction.",
                    "This is Omega.LagrangeSchur.RationalLaurentKernelSeparation.kernel_coercivity."),
                Law("laurent-kernel-gap-upper", "kernel_gap_upper_bound", "The squared chord controls the defect",
                    All(pairs, If(units, LessEq(Minus(one, kernel), Times(new Formula.Fraction(
                        Seq(Range(Sum, h, one, Minus(k, one)), Power(h)),
                        Times(D(4), Group(Minus(k, one)))), Size(Minus(one, Times(C("conj", x), y))))))),
                    "The coefficient is the sum of the squares 1, 4, ..., (k - 1) squared divided by 4(k - 1). For k = 2 it is 1/4. Together with the preceding theorem this bounds 1 - K on both sides by positive multiples of the squared chord at rational unit points, with constants that depend only on k. For a fixed k the defect of a sequence of pairs of rational unit points therefore tends to zero exactly when the chord does.",
                    "This is Omega.LagrangeSchur.RationalLaurentKernelRange.kernel_gap_upper_bound."),
                Law("laurent-kernel-equality", "kernel_eq_one_iff", "The kernel is one only on the diagonal",
                    All(pairs, If(units, Same(Equal(kernel, one), Equal(x, y)))),
                    "Equality of nodes means that the real parts and the imaginary parts are equal rational numbers.",
                    "This is Omega.LagrangeSchur.RationalLaurentKernelSeparation.kernel_eq_one_iff."),
                Law("laurent-energy-nonnegative", "energy_nonnegative", "At most k nodes have nonnegative energy",
                    All(Vars(k, w, z, n), If(And(LessEq(D(2), k), LessEq(n, k),
                            Group(All(i, If(Less(i, n), Equal(Size(C("z", i)), one))))),
                        LessEq(D(0), C("E", k, w, z, n)))),
                    "The weights are arbitrary rational numbers of either sign, and nodes may repeat. The formal statement writes N at most k as N + extra = k and the unit conditions as a finite conjunction over the indices below N.",
                    "This is Omega.LagrangeSchur.RationalLaurentNormalizedKernel.energy_nonnegative."),
                Law("laurent-energy-negative", "witness_energy_negative", "Explicit 2k distinct unit nodes with negative energy",
                    All(k, If(LessEq(D(2), k), And(
                        Group(All(j, Equal(Size(C("node", j)), one))),
                        Group(All(Vars(i, j), Same(Equal(C("node", i), C("node", j)), Equal(i, j)))),
                        Equal(energy, value), Less(energy, D(0))))),
                    "Here node(j) = (1 + ij)/(1 - ij), where i is the imaginary unit, so the real part is (1 - j squared)/(1 + j squared) and the imaginary part is 2j/(1 + j squared). The weight at j, for j from 0 to 2k - 1, is the integer weights(k, j) = (-1) to the power j times C(2k - 1, j) times (1 + j squared) to the power k - 1.",
                    "In the exact value fact is the factorial and e(k) = 1/(4(C(2k, k) - 1)). For k = 2 this gives fact(3) = 6, e(2) = 1/20 and the product 1 * 2 * 5 * 10 = 100, so the energy is -(1/20) * 64 * 36 / (2 * 100) = -72/125.",
                    "All frequencies below k cancel in the weighted sums, and only the term with the negative coefficient -2 e(k)/(4(k - 1)) remains. The last inequality follows from the exact value, because e(k), the powers, the factorial and the product are positive for k at least 2. It is stated separately so that the sign can be cited directly. The four parts are Omega.LagrangeSchur.RationalCayleyIdentifications.node_norm_one, RationalCayleyNodeInjective.node_equivalent_iff, RationalCayleyEnergyClosedFraction.normalized_energy_single_fraction and RationalLaurentNormalizedKernel.witness_energy_strictly_negative."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Group(Formula body) => Seq(Open, body, Close);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula LessEq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Power(Formula body) => new Formula.Power(body, D(2));
    private static Formula Size(Formula node) => new Formula.Power(new Formula.Absolute(node), D(2));
    private static Formula Range(Formula sign, Formula index, Formula from, Formula to) =>
        Seq(sign, Underscore, Grp(Seq(index, Eq, from)), Caret, Grp(to), Sp);
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula All(Formula variables, Formula body) => Seq(Forall, Sp, variables, Comma, Sp, body);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
