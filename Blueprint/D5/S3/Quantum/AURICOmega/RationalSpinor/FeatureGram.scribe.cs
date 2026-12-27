using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class FeatureGramDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/FeatureGram";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), a = F.Id("a"), b = F.Id("b"), u = F.Id("u"), v = F.Id("v");
        Formula n = F.Id("n"), i = F.Id("i"), j = F.Id("j"), pi = Sub("p", i), pj = Sub("p", j), ci = Sub("c", i), cj = Sub("c", j);
        Formula fiveSquares = Plus(Plus(Plus(Plus(Square(SumTo(i, n, ci)), Square(SumTo(i, n, Times(ci, C("w", pi))))),
            Square(SumTo(i, n, Times(ci, C("x", pi))))), Square(SumTo(i, n, Times(ci, C("y", pi))))),
            Square(SumTo(i, n, Times(ci, C("z", pi)))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The signed fidelity of rational unit quaternions is half a dot product of five rational coordinates, so its Gram energies are half a sum of five squares and nonnegative, and it is a dot product of six rational coordinates that two-sided multiplication preserves.",
            H("Gram energies and six coordinates for the signed fidelity"),
            Blocks(
                Paragraph(Text("A spinor p is an integer quaternion num(p) with a positive integer radius r(p) whose square is the squared norm of num(p). It represents the rational unit quaternion num(p)/r(p) and need not be in lowest terms. The signed fidelity of two spinors is kappa(p, q) = (r(p)r(q) + num(p)·num(q)) / (2r(p)r(q)), where the dot is the Euclidean dot product of the four integer coordinates. It equals 1 at q = p and 0 at the antipode of p. Rational values are compared by cross multiplication.")),
                Paragraph(Text("Write w(p), x(p), y(p) and z(p), or w, x, y and z, for the four coordinates of the unit quaternion of p, which are the coordinates of num(p) divided by r(p). The vector feature(p) has the six rational entries 1/2, 1/2, (w + x)/2, (w - x)/2, (y + z)/2 and (y - z)/2, and dot is the ordinary dot product of six rational numbers. The number six is what this construction uses. It is not claimed to be the smallest possible dimension.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("rational-spinor-five-squares", "kappa_spin_five_squares", "Gram energies are half a sum of five squares",
                    And(
                        All("Spinors", ["p", "q"], Eq(HalfOnePlusDot(p, q), C("kappa", p, q))),
                        All("SpinorSequences", ["p"], All("RationalSequences", ["c"], All("N", ["n"], Eq(
                            SumTo(i, n, SumTo(j, n, Times(Times(ci, cj), HalfOnePlusDot(pi, pj)))),
                            new Formula.Fraction(fiveSquares, D(2))))))),
                    "The first clause says that the signed fidelity is half the dot product of the two vectors (1, w, x, y, z) with five rational entries. The second clause sums over the first n indices of a sequence p of spinors and a sequence c of rational weights. The spinors may repeat, the weights may have any sign, and both sides are 0 for n = 0.",
                    "The two clauses are Omega.LagrangeSchur.RationalSpinorGram.kernel_toRatio and energy_squares. The theorem does not mention the rank of a Gram matrix."),
                Law("rational-spinor-gram-nonnegative", "kappa_spin_gram_nonnegative", "Finite Gram energies are nonnegative",
                    All("SpinorSequences", ["p"], All("RationalSequences", ["c"], All("N", ["n"], Le(D(0), SumTo(i, n, SumTo(j, n,
                        Times(Times(ci, cj), C("kappa", pi, pj)))))))),
                    "Here p is a sequence of spinors and c is a sequence of rational numbers, and the sums run over the first n indices. The spinors may repeat, the weights may have any sign, and the empty sum is included.",
                    "This is Omega.LagrangeSchur.RationalSpinorGram.kappa_spin_gram_nonnegative. It follows from the preceding theorem, because a sum of squares of rational numbers is nonnegative."),
                Law("rational-spinor-six-coordinates", "feature_dot_eq_kappa_spin", "Six coordinates whose dot product is the signed fidelity",
                    All("Spinors", ["p", "q"], Eq(C("dot", C("feature", p), C("feature", q)), C("kappa", p, q))),
                    "The equality is equality of rational numbers. The two constant entries contribute 1/2, and each pair of sum and difference contributes half the product of the matching coordinates.",
                    "This is Omega.LagrangeSchur.RationalSpinorFeatureSix.dot6_feature_toRatio."),
                Law("rational-spinor-bilateral-action", "bilateral_action_preserves_dot", "The two-sided action preserves the six-coordinate dot product",
                    All("Spinors", ["a", "b"], And(
                        All("Spinors", ["p"], Eq(C("act", a, b, C("feature", p)), C("feature", Times(Times(a, p), Bar(b))))),
                        All("SixVectors", ["u", "v"], Eq(C("dot", C("act", a, b, u), C("act", a, b, v)), C("dot", u, v))))),
                    "The map act(a, b) fixes the first two entries of a six-vector. It reads the other four as (w + x)/2, (w - x)/2, (y + z)/2 and (y - z)/2, multiplies the quaternion (w, x, y, z) by the unit quaternion of a on the left and by the conjugate of that of b on the right, and forms sums and differences again. The first clause says that on the coordinates of a spinor p this is the passage from p to a p conj(b). The second clause concerns all six-vectors with rational entries. Equality is entrywise equality of rational numbers.",
                    "The two clauses are Omega.LagrangeSchur.RationalSpinorFeatureSix.act6_feature6 and dot6_act6."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula HalfOnePlusDot(Formula p, Formula q) => new Formula.Fraction(
        Plus(Plus(Plus(Plus(D(1), Times(C("w", p), C("w", q))), Times(C("x", p), C("x", q))),
            Times(C("y", p), C("y", q))), Times(C("z", p), C("z", q))), D(2));
    private static Formula Square(Formula body) => new Formula.Power(Grp(Seq(Open, body, Close)), D(2));
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Bar(Formula body) => Grp(Seq(Overline, Grp(body)));
    private static Formula Sub(string name, Formula index) => new Formula.Subscript(F.Id(name), index);
    private static Formula SumTo(Formula index, Formula bound, Formula body) =>
        Seq(new Formula.Subscript(F.Sum, Lt(index, bound)), Sp, body);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
