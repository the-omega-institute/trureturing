using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class MekeraEndpointPreservationRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/ZeroDivisor/MekeraEndpointPreservationRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/mekerasomeryesil2026annihilatordigraphs");

    private static readonly Formula S = F.Id("S");
    private static readonly Formula X = F.Id("x");
    private static readonly Formula Y = F.Id("y");
    private static readonly Formula W = F.Id("w");
    private static readonly Formula Z = F.Id("z");
    private static readonly Formula Edge = F.Id("E");
    private static readonly Formula Zero = D(0);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A binary matrix submonoid and its opposite refute endpoint preservation.",
        H("Sinks and sources can lose endpoint status"),
        Blocks(
            Definition("zero-divisor", "zeroDivisor", "One-sided zero divisors", ZeroDivisorFormula(),
                "A zero divisor has a nonzero annihilator on at least one side. In a nontrivial "
                + "semigroup with zero, zero itself belongs to this set."),
            Definition("ordinary-arc", "gammaArc", "The ordinary zero-divisor digraph", GammaFormula(),
                "A vertex is a nonzero zero divisor. An ordinary arc uses "
                + "distinct vertices and the ordered product of its tail and head."),
            Definition("sink", "isSink", "Sinks", EndpointFormula(true),
                "A sink has no outgoing arc and has at least one incoming arc."),
            Definition("source", "isSource", "Sources", EndpointFormula(false),
                "A source has no incoming arc and has at least one outgoing arc."),
            Definition("preservation-claim", "claim", "The Section 7 preservation assertion", ClaimFormula(),
                "The carrier ranges over semigroups with absorbing zero in Type 0. Some element "
                + "must have no nonzero annihilator on either side. Each sink or source of the "
                + "ordinary digraph must be a sink or source of the annihilator digraph. Here arc "
                + "is the ordered relation of Definition 4.1, with witnesses in the carrier."),
            Describe.Lean(DescribeId.Create("preservation-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("Both kinds of endpoint can fail to persist"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Name("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "In the three-by-three matrices over the binary field, the submonoid consists "
                        + "of zero, the identity, x = E11 + E22, y = E23 + E33, t = E11 + E13, "
                        + "a = E23, b = E13 and c = E11. These eight matrices are distinct and "
                        + "multiplication closes on them. The identity has no nonzero annihilator. "
                        + "The six other nonzero matrices are exactly the digraph vertices.")),
                    Paragraph(Text(
                        "The product yx is zero, while x times any nonzero element is nonzero. "
                        + "Thus x is a sink in the ordinary digraph. The identity witnesses the "
                        + "annihilator arc from y to x. The reverse arc has left witness t, since "
                        + "xy = a, ta = 0, tx = c and ty = b, with c and b nonzero. Both incident directions therefore "
                        + "occur at x in the annihilator digraph.")),
                    Paragraph(Text(
                        "Passing to the opposite submonoid preserves vertices and reverses both "
                        + "arc relations. In the annihilator digraph a left witness becomes a right "
                        + "witness and conversely. The same x is a source of the opposite ordinary "
                        + "digraph and has arcs in both directions in its annihilator digraph."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mekera-somer-yesil-endpoint-preservation"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string id, string declaration, string title,
        Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Name(name), args);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Binder(Formula variables, Formula type) => Seq(variables, Colon, Sp, type);
    private static Formula Quantify(Formula quantifier, Formula binder, Formula body) =>
        Seq(quantifier, Sp, binder, Comma, Sp, body);
    private static Formula Carrier(Formula type, params string[] instances)
    {
        var binder = Par(Binder(S, type));
        return instances.Aggregate(binder, (previous, instance) =>
            Seq(previous, Sp, OpenBracket, Call(instance, S), CloseBracket));
    }

    private static Formula And(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);
    private static Formula Or(Formula left, Formula right) => Seq(left, Sp, Lor, Sp, right);
    private static Formula Arrow(Formula left, Formula right) => Seq(left, Sp, To, Sp, right);
    private static Formula IffFormula(Formula left, Formula right) => Seq(left, Sp, Iff, Sp, right);

    private static Formula ZeroDivisorFormula() =>
        Quantify(Forall, Carrier(Name("Type"), "Mul", "Zero"),
            Quantify(Forall, Binder(X, S),
                IffFormula(Call("zeroDivisor", X),
                    Quantify(Exists, Binder(W, S),
                        And(NotEqual(W, Zero), Par(Or(Equal(Multiply(X, W), Zero),
                            Equal(Multiply(W, X), Zero))))))));

    private static Formula GammaFormula() =>
        Quantify(Forall, Carrier(Name("Type"), "Mul", "Zero"),
            Quantify(Forall, Binder(Seq(X, Sp, Y), S),
                IffFormula(Call("gammaArc", X, Y),
                    And(Call("vertex", X), And(Call("vertex", Y),
                        And(NotEqual(X, Y), Equal(Multiply(X, Y), Zero)))))));

    private static Formula EndpointFormula(bool sink)
    {
        var outgoing = Apply(Edge, X, Y);
        var incoming = Apply(Edge, Y, X);
        var absent = Quantify(Forall, Binder(Y, S), new Formula.Not(sink ? outgoing : incoming));
        var present = Quantify(Exists, Binder(Y, S), sink ? incoming : outgoing);
        return Quantify(Forall, Carrier(Name("Type")),
            Quantify(Forall, Binder(Edge, Arrow(S, Arrow(S, Name("Prop")))),
                Quantify(Forall, Binder(X, S),
                    IffFormula(Call(sink ? "isSink" : "isSource", Edge, X), And(Par(absent), Par(present))))));
    }

    private static Formula ClaimFormula()
    {
        var proper = Quantify(Exists, Binder(Z, S), new Formula.Not(Call("zeroDivisor", Z)));
        var gamma = Name("gammaArc");
        var arc = Name("arc");
        var from = Or(Call("isSink", gamma, X), Call("isSource", gamma, X));
        var to = Or(Call("isSink", arc, X), Call("isSource", arc, X));
        return IffFormula(Name("claim"),
            Quantify(Forall, Carrier(new Formula.Subscript(Name("Type"), Zero), "SemigroupWithZero"),
                Arrow(Par(proper), Quantify(Forall, Binder(X, S), Arrow(Par(from), Par(to))))));
    }
}
