using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class TwoBoostRapidityBudgetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget.";
    private static Formula R => NumberField("R");
    private static Formula C => Call("cosh", Div(S, D(2)));
    private static Formula X => F.Id("x");
    private static Formula Y => F.Id("y");
    private static Formula Z => F.Id("z");
    private static Formula S => F.Id("s");
    private static Formula A => F.Id("a");
    private static Formula B => F.Id("b");
    private static Formula Theta => F.Id("theta");
    private static Formula Endpoint => Sub(X, Div(Height, Sub(C, X)));
    private static Formula Gap => Multiply(D(2), Call("arcosh", Endpoint));
    private static Formula Sum => Add(A, B);
    private static Formula Phase => Call("phasePoint", A, B, Theta);
    private static Formula Target => Equal(Phase, Z);
    private static Formula Minor => Sub(X, D(1));
    private static Formula Height => new Formula.Power(Y, D(2));
    private static Formula DiskBound => Rel(Height, FormulaRelationOperator.LessThanOrEqual, Multiply(Minor, Sub(C, X)));
    private static Formula Cost => Multiply(D(2), Call("arcosh", Add(X, Div(Height, Minor))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact joint phase image and the least sum of input rapidities for two planar boosts.",
        H("Total rapidity for two planar boosts"),
        Blocks(
            Paragraph(Text("Use the orientation and phase of Quantum Geometry §17.3. For a target z, write " +
                "x = Re z and y = Im z. The phase modulus is cosh of half the resultant rapidity and the " +
                "phase argument is half the signed Wigner rotation. The input budget counts full rapidities.")),
            Result("phase_disk", "Exact and bounded sum",
                "For a nonnegative budget s, set C = cosh(s/2). Both images fill the closed disk with " +
                "diameter [1,C]. For a given split the hyperbolic addition and subtraction formulas give " +
                "endpoints D = cosh((a − b)/2) and C. The circle equation is y² = (x − D)(C − x). " +
                "The disk inequality bounds the recovered D below by one, so the arcosh split realizes the " +
                "point by the joint circle criterion. At the right tip the split (s,0) suffices. The disk " +
                "inequality is monotone in C, which gives the bounded-sum image.",
                If(Rel(D(0), FormulaRelationOperator.LessThanOrEqual, S),
                    And(Equivalent(Reachable(Equal(Sum, S)), Disk()),
                        Equivalent(Reachable(Rel(Sum, FormulaRelationOperator.LessThanOrEqual, S)), Disk())))),
            Result("inverse_split", "Inverse unordered split",
                "At x < C, division by C − x fixes the inner endpoint D and arcosh recovers the unsigned " +
                "difference d. The two orders of the split produce the same phase circle. For nonnegative " +
                "inputs this point has positive circle radius, so the joint circle criterion fixes the " +
                "relative direction modulo a full turn. In particular z = 1 with s > 0 gives equal inputs " +
                "and the opposing direction.",
                If(And(Equal(Sum, S), Rel(D(1), FormulaRelationOperator.LessThanOrEqual, X), Rel(X, FormulaRelationOperator.LessThan, C), DiskBound),
                    Equivalent(Ex("theta", R, Target),
                        Or(Ordered(A, B), Ordered(B, A))))),
            Result("right_tip", "All directions at the right tip",
                "Every nonnegative split reaches C at aligned axes. Each zero input allows every direction, " +
                "including the collapsed disk s = 0. For a pair of nonzero inputs, reaching the tip requires " +
                "cosine one.",
                Equivalent(Equal(Phase, Call("cosh", Div(Sum, D(2)))), Alignment())),
            Result("attainable_sums", "Exact attainable sums and minimum",
                "The identity phase has minimum zero. At x > 1, rearrange the disk inequality to " +
                "C ≥ x + y²/(x − 1), then use monotonicity of cosh on nonnegative half-rapidities. " +
                "Every sum at or above the resulting threshold is attained. A phase with x = 1 and " +
                "nonzero imaginary part is excluded, as is every phase with x < 1.",
                Equivalent(Reachable(Equal(Sum, S)),
                    Or(And(Equal(Z, D(1)), Rel(D(0), FormulaRelationOperator.LessThanOrEqual, S)),
                        And(Rel(D(1), FormulaRelationOperator.LessThan, X), Rel(Cost, FormulaRelationOperator.LessThanOrEqual, S))))),
            Result("minimizing_splits", "Equality at the minimum",
                "At x > 1 with y nonzero, the minimum puts the target on the disk boundary away from the " +
                "right tip. Comparing the circle and disk equalities forces D = 1 and hence equal inputs. " +
                "At a real x > 1 the target is the right tip of its minimum disk. Every split attains it " +
                "with aligned axes, and a zero input removes the direction constraint.",
                If(And(Rel(D(1), FormulaRelationOperator.LessThan, X), Equal(Sum, Cost)),
                    And(If(And(NotEqual(Y, D(0)), Target), Equal(A, B)),
                        If(Equal(Y, D(0)), Equivalent(Target, Alignment()))))))));

    private static Formula Disk() => And(Rel(D(1), FormulaRelationOperator.LessThanOrEqual, X), Rel(X, FormulaRelationOperator.LessThanOrEqual, C), DiskBound);

    private static Formula Reachable(Formula budget) =>
        Ex("a", R, Ex("b", R, Ex("theta", R,
            And(Rel(D(0), FormulaRelationOperator.LessThanOrEqual, A), Rel(D(0), FormulaRelationOperator.LessThanOrEqual, B), budget, Target))));

    private static Formula Ordered(Formula first, Formula second) =>
        And(Equal(first, Div(Add(S, Gap), D(2))), Equal(second, Div(Sub(S, Gap), D(2))));

    private static Formula Alignment() =>
        Or(Equal(A, D(0)), Or(Equal(B, D(0)), Equal(Call("cos", Theta), D(1))));

    private static Formula NumberField(string name) => Seq(Mathbb, Grp(F.Id(name)));
    private static Formula Sub(Formula left, Formula right) => Subtract(left, right);
    private static Formula Div(Formula numerator, Formula denominator) =>
        new Formula.Fraction(numerator, denominator);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula left, FormulaRelationOperator rel, Formula right) =>
        new Formula.Relation(left, rel, right);
    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula And(params Formula[] terms) =>
        terms.Reverse().Aggregate((right, left) => new Formula.Logic(left, FormulaLogicOperator.And, right));

    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);

    private static DocumentBlock Result(string name, string title, string prose, Formula formula) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
