using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.CharacterSums;

internal sealed class TraceEvaluationCodeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/CharacterSums/TraceEvaluationCode.";
    private static readonly LibraryNoteRef Delsarte =
        LibraryNoteRef.Create("D5/L/CharacterSums/delsarte1975subfield");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Monomial orbits compute the image, fiber sizes and reflected dual of trace evaluation.",
        H("Frobenius Support of Trace Evaluation Codes"),
        Blocks(
            Node("last", "Last interpolation index", Last(),
                "The full-length polynomial evaluation space uses degrees from zero through this index.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("interpolate", "Full-field interpolant", Interpolate(),
                "Use Lagrange interpolation at all elements of a finite field. The interpolant has degree less than the field cardinality.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("reduceLabel", "Reduction of positive labels", ReduceLabel(),
                "A positive exponent is reduced by subtracting one before taking the remainder, then adding one. "
                    + "This preserves evaluation at zero and keeps the constant and last labels distinct.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("orbitLabels", "Frobenius exponent support", OrbitLabels(),
                "For finite fields F over K, take exponents from zero through r and Frobenius iterates below the extension degree. "
                    + "The set contains the distinct reduced labels.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("orbitLabels_last_card", "All labels occur at the last cutoff", LastOrbitLabelCount(),
                "Every interpolation label is already an initial exponent at this cutoff. "
                    + "Reduction gives only interpolation labels.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("traceEval", "Trace evaluation map", TraceEval(),
                "The domain is the K-linear space of F-polynomials of degree strictly less than r+1. "
                    + "Send a polynomial to its evaluation word followed coordinatewise by the field trace.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("traceCode", "Image of trace evaluation", TraceCode(),
                "The image is a K-linear code with one coordinate for each element of F.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("finrank_traceCode", "Dimension of the trace code", TraceCodeDimension(),
                "After extending scalars to F, the image spans the reduced monomials indexed by the Frobenius support. "
                    + "Independence of distinct reduced monomials and scalar extension give the dimension over K.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("mem_traceCode_iff_orbit_support", "Image membership from exponent support", ImageSupport(),
                "Over finite fields F over K with finite separable extension, embed the word in F and interpolate. "
                    + "The word belongs to the trace code exactly when each coefficient outside the selected support vanishes. "
                    + "Descent applies the trace after multiplication by a scalar of trace one.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("card_traceEval_fiber", "Polynomial lifts of a trace word", TraceFiberCardinality(),
                "An image word has a nonempty fiber. Translation identifies the fiber with the kernel of the trace evaluation map. "
                    + "Rank–nullity computes its dimension and hence its cardinality.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("IsTraceDual", "Trace-code orthogonality", IsTraceDual(),
                "Pair the word by the K-valued dot product with every word in the trace image.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("dualOrbitLabels", "Allowed reflected labels", DualOrbitLabels(),
                "Keep the constant and the interior labels whose reflections in the last index avoid the trace support.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Delsarte)),
            Node("isTraceDual_iff_orbit_support", "Dual membership at a proper cutoff", DualSupport(),
                "At cutoffs below the last index, a moment pairs a reduced monomial with the coefficient at the reflected label. "
                    + "Taking the full Frobenius support gives the coefficient test for the dual. "
                    + "This is the evaluation-code instance of Delsarte trace and subfield-subcode duality.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Delsarte)),
            Node("isTraceDual_last", "Zero dual at the last cutoff", LastDual(),
                "The last moment supplies the additional constraint on the constant coefficient. "
                    + "Together the moment constraints kill all coefficients of the interpolant.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Delsarte)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
        DescribeId.Create("traceevaluationcode-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(Text(prose))), role);

    private static Formula Last()
    {
        return A("F", T, E(C("last", F.Id("F")), Sub(QCard(F.Id("F")), D(1))));
    }

    private static Formula Interpolate()
    {
        return A("F", T, A("u", Arrow(F.Id("F"), F.Id("F")), E(C("interpolate", F.Id("u")), C("lagrange", F.Id("F"), F.Id("u")))));
    }

    private static Formula ReduceLabel()
    {
        return A("N", N, A("n", N, Both(Impl(E(F.Id("n"), D(0)), E(C("reduce", F.Id("N"), F.Id("n")), D(0))), Impl(NotEq(F.Id("n"), D(0)), E(C("reduce", F.Id("N"), F.Id("n")), PlusOne(C("mod", Sub(F.Id("n"), D(1)), F.Id("N"))))))));
    }

    private static Formula OrbitLabels()
    {
        return A("K", T, A("F", T, A("r", N, E(C("orbitLabels", F.Id("K"), F.Id("F"), F.Id("r")), Bag(Cond(C("reduce", C("last", F.Id("F")), Mul(F.Id("e"), Pow(QCard(F.Id("K")), F.Id("i")))), Both(Q(F.Id("e"), F.Id("r")), L(F.Id("i"), C("finrank", F.Id("K"), F.Id("F"))))))))));
    }

    private static Formula LastOrbitLabelCount()
    {
        return A("K", T, A("F", T, E(QCard(C("orbitLabels", F.Id("K"), F.Id("F"), C("last", F.Id("F")))), QCard(F.Id("F")))));
    }

    private static Formula TraceEval()
    {
        return A("K", T, A("F", T, A("r", N, A("P", C("degreeLessThan", F.Id("F"), PlusOne(F.Id("r"))), A("x", F.Id("F"), E(C("traceEval", F.Id("K"), F.Id("F"), F.Id("r"), F.Id("P"), F.Id("x")), C("trace", F.Id("K"), F.Id("F"), C("eval", F.Id("P"), F.Id("x")))))))));
    }

    private static Formula TraceCode()
    {
        return A("K", T, A("F", T, A("r", N, E(C("traceCode", F.Id("K"), F.Id("F"), F.Id("r")), C("range", C("traceEval", F.Id("K"), F.Id("F"), F.Id("r")))))));
    }

    private static Formula TraceCodeDimension()
    {
        return A("K", T, A("F", T, A("r", N, E(C("finrank", F.Id("K"), C("traceCode", F.Id("K"), F.Id("F"), F.Id("r"))), QCard(C("orbitLabels", F.Id("K"), F.Id("F"), F.Id("r")))))));
    }

    private static Formula ImageSupport()
    {
        return A("K", T, A("F", T, A("r", N, A("u", Arrow(F.Id("F"), F.Id("K")), IfAndOnlyIf(InSet(F.Id("u"), C("traceCode", F.Id("K"), F.Id("F"), F.Id("r"))), A("j", N, Impl(Outside(F.Id("j"), C("orbitLabels", F.Id("K"), F.Id("F"), F.Id("r"))), E(C("coeff", C("interpolate", C("embed", F.Id("K"), F.Id("F"), F.Id("u"))), F.Id("j")), D(0)))))))));
    }

    private static Formula TraceFiberCardinality()
    {
        return A("K", T, A("F", T, A("r", N, A("u", Arrow(F.Id("F"), F.Id("K")), Impl(InSet(F.Id("u"), C("traceCode", F.Id("K"), F.Id("F"), F.Id("r"))), E(QCard(Bag(Cond(F.Id("P"), Both(InSet(F.Id("P"), C("degreeLessThan", F.Id("F"), PlusOne(F.Id("r")))), E(C("traceEval", F.Id("K"), F.Id("F"), F.Id("r"), F.Id("P")), F.Id("u")))))), Pow(QCard(F.Id("K")), Sub(Mul(C("finrank", F.Id("K"), F.Id("F")), PlusOne(F.Id("r"))), QCard(C("orbitLabels", F.Id("K"), F.Id("F"), F.Id("r")))))))))));
    }

    private static Formula IsTraceDual()
    {
        return A("K", T, A("F", T, A("r", N, A("u", Arrow(F.Id("F"), F.Id("K")), IfAndOnlyIf(C("isTraceDual", F.Id("K"), F.Id("F"), F.Id("r"), F.Id("u")), A("v", Arrow(F.Id("F"), F.Id("K")), Impl(InSet(F.Id("v"), C("traceCode", F.Id("K"), F.Id("F"), F.Id("r"))), E(C("dot", F.Id("u"), F.Id("v")), D(0)))))))));
    }

    private static Formula DualOrbitLabels()
    {
        return A("K", T, A("F", T, A("r", N, E(C("dualLabels", F.Id("K"), F.Id("F"), F.Id("r")), Bag(Cond(F.Id("j"), Both(Q(D(0), F.Id("j")), L(F.Id("j"), C("last", F.Id("F"))), Seq(E(F.Id("j"), D(0)), Sp, Lor, Sp, Outside(Sub(C("last", F.Id("F")), F.Id("j")), C("orbitLabels", F.Id("K"), F.Id("F"), F.Id("r")))))))))));
    }

    private static Formula DualSupport()
    {
        return A("K", T, A("F", T, A("r", N, A("u", Arrow(F.Id("F"), F.Id("K")), Impl(L(F.Id("r"), C("last", F.Id("F"))), IfAndOnlyIf(C("isTraceDual", F.Id("K"), F.Id("F"), F.Id("r"), F.Id("u")), A("j", N, Impl(Outside(F.Id("j"), C("dualLabels", F.Id("K"), F.Id("F"), F.Id("r"))), E(C("coeff", C("interpolate", C("embed", F.Id("K"), F.Id("F"), F.Id("u"))), F.Id("j")), D(0))))))))));
    }

    private static Formula LastDual()
    {
        return A("K", T, A("F", T, A("u", Arrow(F.Id("F"), F.Id("K")), IfAndOnlyIf(C("isTraceDual", F.Id("K"), F.Id("F"), C("last", F.Id("F")), F.Id("u")), E(F.Id("u"), D(0))))));
    }

    private static Formula A(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula T => F.Id("Type");

    private static Formula E(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);

    private static Formula L(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThan, y);

    private static Formula Q(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);

    private static Formula NotEq(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.NotEqual, y);

    private static Formula Impl(Formula x, Formula y) => Seq(x, Sp, Implies, Sp, y);

    private static Formula Both(params Formula[] formulas) =>
        Seq(formulas.SelectMany((formula, index) => index == 0
            ? new Formula[] { Open, formula, Close }
            : new Formula[] { Sp, Land, Sp, Open, formula, Close }).ToArray());

    private static Formula IfAndOnlyIf(Formula x, Formula y) => Seq(x, Sp, Iff, Sp, y);

    private static Formula PlusOne(Formula x) => Seq(Open, x, Sp, Plus, Sp, D(1), Close);

    private static Formula Sub(Formula x, Formula y) => Seq(x, Sp, Minus, Sp, y);

    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);

    private static Formula Pow(Formula x, Formula y) => new Formula.Power(x, y);

    private static Formula InSet(Formula x, Formula set) => Seq(x, Sp, InMacro, Sp, set);

    private static Formula Outside(Formula x, Formula set) =>
        Seq(Neg, Sp, Open, InSet(x, set), Close);

    private static Formula Arrow(Formula x, Formula y) => Seq(x, Sp, To, Sp, y);

    private static Formula QCard(Formula x) => C("card", x);

    private static Formula Bag(Formula condition) => Seq(OpenBrace, condition, CloseBrace);

    private static Formula Cond(Formula x, Formula condition) => Seq(x, Sp, Mid, Sp, condition);
}
