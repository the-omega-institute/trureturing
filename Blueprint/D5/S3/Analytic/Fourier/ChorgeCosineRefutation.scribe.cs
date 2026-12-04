using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class ChorgeCosineRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/ChorgeCosineRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AnalyticClosure/chorgedixitkumar2026mittag");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two integrations by parts justify complex differentiation of the cosine series. At k=1 and w=1 the last addend in (5.8) makes the printed right side exceed the left side by π/2.",
        H("Cosine differentiation in Chorge–Dixit–Kumar Corollary 5.3"),
        Blocks(
            Definition("cosineIntegral", "Improper cosine integral",
                All("n", Naturals, All("f", Arrow(Reals, Complexes), Eqn(Call("J", N, Fn),
                    Limit(T, Seq(Plus, Infty), TruncatedIntegral(Fn))))),
                "The Lean index n starts at zero and corresponds to m=n+1 in the paper."),
            Definition("cosineSeries", "Cosine series",
                All("f", Arrow(Reals, Complexes), Eqn(Call("S", Fn),
                    Seq(Sum, Underscore, Grp(Eqn(N, D(0))), Caret, Grp(Infty), Call("J", N, Fn)))),
                "The series sums the separately evaluated improper integrals."),
            Definition("powerPair", "Principal power kernels",
                All("w", Complexes, All("z", Complexes, All("t", Reals, Eqn(PowerPair,
                    Add(PowerReciprocal(Shift(false)), PowerReciprocal(Shift(true))))))),
                "Both complex powers use the principal branch."),
            Definition("logPair", "Principal logarithmic kernels",
                All("k", Naturals, All("w", Complexes, All("t", Reals, Eqn(LogPair,
                    Add(LogQuotient(Shift(false)), LogQuotient(Shift(true))))))),
                "Both logarithms are principal."),
            Definition("printedCorrection", "Addend in the printed equation",
                All("k", Naturals, All("w", Complexes, Eqn(Call("A", K, W),
                    new Formula.Fraction(
                        Seq(Scale(Sub(K, D(2))), Par(Sub(LogPower(Seq(Minus, Iw)), LogPower(Iw)))), Iw)))),
                "The exponent k−2 is an integer, including at k=0 and k=1."),
            Definition("printedLeft", "Printed derivative limit",
                All("k", Naturals, All("w", Complexes, Eqn(Call("B", K, W), Limit(Z, D(0), Derivative)))),
                "The derivative is taken over ℂ before the limit through the punctured neighborhood of zero."),
            Definition("printedRight", "Printed right-hand side",
                All("k", Naturals, All("w", Complexes, Eqn(Call("C", K, W),
                    Add(LogarithmicSide, Call("A", K, W))))),
                "The printed formula adds A(k,w) to the scaled logarithmic cosine series."),
            Definition("claim", "Corollary 5.3, equation (5.8)",
                Eqn(V("claim"), Par(All("k", Naturals, All("w", Reals,
                    If(Less(D(0), W), Eqn(Call("B", K, W), Call("C", K, W))))))),
                "The printed claim quantifies over all natural orders and all positive real parameters."),
            Entry("corrected", "Corrected identity on the right half-plane", Corrected(),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "For fixed k and w with positive real part, the improper power integrals exist and their values are summable for every |z|<1/8. The improper logarithmic integrals also exist and their values are summable. The complex derivative limit equals the logarithmic series scaled by (−2)^k.",
                "The imaginary parts of t−iw and t+iw are −Re(w) and Re(w), so both paths avoid the principal branch cut. Two integrations by parts express each integral as minus the sum of a boundary derivative at zero and an integral of the second spatial derivative, divided by (2π(n+1))². An integrable bound on the second derivative and its parameter derivatives gives a summable bound in n and justifies complex differentiation of the series."),
            Entry("result", "Refutation of equation (5.8)", new Formula.Not(V("claim")),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "At k=1 and w=1 the principal logarithms at −i and i are −iπ/2 and iπ/2. The printed addend is π/2. The corrected identity then gives printed left minus printed right equal to −π/2.")),
        []));

    private static DocumentBlock Definition(string name, string title, Formula formula, string body) =>
        Entry(name, title, formula, DescribeRole.Definition, AssessedProvenance.FromRepo(Source), body);

    private static DocumentBlock Entry(string name, string title, Formula formula,
        DescribeRole role, AssessedProvenance provenance, params string[] paragraphs) => Describe.Lean(
        DescribeId.Create("chorge-cosine-" + name.ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
        provenance, Blocks(paragraphs.Select(p => Paragraph(Text(p))).ToArray()), role);

    private static Formula V(string name) => F.Id(name);
    private static Formula N => V("n");
    private static Formula K => V("k");
    private static Formula W => V("w");
    private static Formula Z => V("z");
    private static Formula T => V("T");
    private static Formula X => V("t");
    private static Formula Fn => V("f");
    private static Formula Iw => Seq(V("i"), W);
    private static Formula Naturals => Seq(Mathbb, Grp(V("N")));
    private static Formula Reals => Seq(Mathbb, Grp(V("R")));
    private static Formula Complexes => Seq(Mathbb, Grp(V("C")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula If(Formula premise, Formula conclusion) => Seq(premise, Sp, Implies, Sp, conclusion);
    private static Formula Arrow(Formula a, Formula b) => Seq(a, Sp, To, Sp, b);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => Seq(a, Minus, b);
    private static Formula Limit(Formula variable, Formula target, Formula body) =>
        Seq(Lim, Underscore, Grp(Seq(variable, To, target)), Sp, body);
    private static Formula Scale(Formula exponent) => new Formula.Power(Par(Seq(Minus, D(2))), exponent);
    private static Formula Shift(bool plus) => plus ? Add(X, Iw) : Sub(X, Iw);
    private static Formula PowerReciprocal(Formula value) =>
        new Formula.Fraction(D(1), new Formula.Power(Par(value), Add(Seq(D(2), Z), D(1))));
    private static Formula LogPower(Formula value) => new Formula.Power(Call("log", value), K);
    private static Formula LogQuotient(Formula value) => new Formula.Fraction(LogPower(value), value);
    private static Formula PowerPair => Call("P", W, Z, X);
    private static Formula LogPair => Call("Q", K, W, X);
    private static Formula Kernel(Formula value) => Par(Seq(X, Mapsto, value));
    private static Formula TruncatedIntegral(Formula f) =>
        Seq(Int, Underscore, Grp(D(0)), Caret, Grp(T), f, Par(X),
            Call("cos", Seq(D(2), Pi, Par(Add(N, D(1))), X)), Sp, V("d"), X);
    private static Formula Derivative =>
        Seq(new Formula.Fraction(new Formula.Power(Seq(V("d")), K),
            Seq(V("d"), new Formula.Power(Z, K))), Call("S", Kernel(PowerPair)));
    private static Formula LogarithmicSide => Seq(Scale(K), Call("S", Kernel(LogPair)));
    private static Formula Converges(Formula f) => Seq(
        Par(All("n", Naturals, Eqn(
            Limit(T, Seq(Plus, Infty), TruncatedIntegral(f)), Call("J", N, f)))),
        Sp, Land, Sp, Call("Summable", Par(Seq(N, Mapsto, Call("J", N, f)))));
    private static Formula Corrected() => All("k", Naturals, All("w", Complexes,
        If(Less(D(0), Call("Re", W)), Seq(
            Par(All("z", Complexes, If(Less(new Formula.Norm(Z), new Formula.Fraction(D(1), D(8))),
                Converges(Kernel(PowerPair))))),
            Sp, Land, Sp, Par(Converges(Kernel(LogPair))),
            Sp, Land, Sp, Eqn(Limit(Z, D(0), Derivative), LogarithmicSide)))));
}
